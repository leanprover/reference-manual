#!/usr/bin/env python3
import argparse
import json
import os
import re
import urllib.request
from release_utils import (
    run_git_command,
    is_git_ancestor,
    find_latest_version,
    find_latest_stable_version,
)
from pathlib import Path
import importlib.util


def load_verso_csp_helper():
    """
    Load Verso's Content Security Policy helper from a Verso checkout.

    The checkout is in the directory given in the environment variable VERSO_DIR. If VERSO_DIR
    is unset, it is in .lake/packages/verso, which is maintained by Lake. It should be at the
    commit in lake-manifest.json.
    """
    default = Path(__file__).resolve().parent.parent / ".lake" / "packages" / "verso"
    verso_dir = Path(os.environ.get("VERSO_DIR", default))
    helper = verso_dir / "deploy" / "extend_content_security_policy.py"
    spec = importlib.util.spec_from_file_location(
        "extend_content_security_policy", helper
    )
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


extend_policy = load_verso_csp_helper().extend_policy


def add_metadata(directory, version_name, site_dir, extensions=(".html", ".htm")):
    """
    Recursively walk through `directory`, find all HTML files,
    and insert extra elements at the beginning of `<head>`.

    Presently we insert an instruction to robots not to crawl

    Args:
      directory (Path): The directory in which to recursively modify files
      version_name (str): The version name (e.g. "4.25.0-rc2", "latest", "stable")
      site_dir (str): The site directory for canonical URLs ("reference" or "tutorials")
    """
    for root, _, files in os.walk(directory):
        for filename in files:
            if filename.lower().endswith(extensions):
                filepath = os.path.join(root, filename)
                with open(filepath, "r", encoding="utf-8", errors="ignore") as f:
                    content = f.read()

                # Only edit if <head> exists and we haven't already added the meta tag
                if "<head>" in content and 'name="robots"' not in content:
                    href = f"https://lean-lang.org/doc/{site_dir}/{root}/{filename}".removesuffix(
                        "index.html"
                    )
                    noindex = (
                        ""
                        if version_name == "latest"
                        else '\n<meta name="robots" content="noindex">'
                    )
                    new_content = content.replace(
                        "<head>",
                        f'''<head>{noindex}
                        <link rel="canonical" href="{href}" />
                        ''',
                    )

                    # Write back the modified file
                    with open(filepath, "w", encoding="utf-8") as f:
                        f.write(new_content)
                    print(f"Updated: {filepath}")
                else:
                    print(f"Skipped: {filepath}")


def fetch_verso_unicode_js():
    """
    Fetch the latest Unicode input JavaScript files from Verso's main branch.
    Returns a dict mapping filename to bytes content.
    """
    base_url = "https://raw.githubusercontent.com/leanprover/verso/refs/heads/main/static-web/search/"
    filenames = ["unicode-input.min.js", "unicode-input-component.min.js"]
    result = {}
    for filename in filenames:
        url = base_url + filename
        print(f"Fetching {url}")
        with urllib.request.urlopen(url) as response:
            result[filename] = response.read()
    return result


def replace_unicode_js(deploy_dir, verso_js):
    """
    Replace the Unicode input JavaScript files in every version directory with
    the latest versions fetched from Verso's main branch.

    Handles both historical path layouts:
      - static/search/   (versions up to ~4.21)
      - -verso-search/   (versions from ~4.22 onwards)

    Args:
        deploy_dir (str): Directory containing all versions
        verso_js (dict): Mapping from filename to bytes content
    """
    for inner in Path(deploy_dir).iterdir():
        if inner.is_dir() and (inner / "index.html").is_file():
            for search_dir in [inner / "-verso-search", inner / "static" / "search"]:
                if search_dir.is_dir():
                    for filename, content in verso_js.items():
                        filepath = search_dir / filename
                        if filepath.exists():
                            with open(filepath, "wb") as f:
                                f.write(content)
                            print(f"Replaced: {filepath}")
                        else:
                            print(f"Not found, skipping: {filepath}")


# The Verso commit from which the permalink and search scripts are taken.
VERSO_SCRIPTS_REF = "72f606748cc5f4e1ce9f6d0b7abbd37cf767c9fd"


def fetch_verso_scripts():
    """
    Fetch Verso's permalink and search scripts at VERSO_SCRIPTS_REF.
    Returns a dict mapping filename to text content.

    If the environment variable VERSO_SCRIPTS_DIR is set, the files are read from that directory
    instead, laid out as in Verso's static-web/ directory.
    """
    paths = {
        "find.js": "find.js",
        "search-highlight.js": "search/search-highlight.js",
        "search-box.js": "search/search-box.js",
    }
    local_dir = os.environ.get("VERSO_SCRIPTS_DIR")
    result = {}
    for filename, path in paths.items():
        if local_dir:
            result[filename] = Path(local_dir, path).read_text(encoding="utf-8")
        else:
            url = f"https://raw.githubusercontent.com/leanprover/verso/{VERSO_SCRIPTS_REF}/static-web/{path}"
            print(f"Fetching {url}")
            with urllib.request.urlopen(url) as response:
                result[filename] = response.read().decode("utf-8")
    return result


def update_find_page(version_dir, find_js):
    """
    Replace the script in a version's find/index.html with Verso's current find.js.

    The page's cross-reference data is kept. Older pages declare it with `let xref`, and the
    updated page declares it as `window.xref`. Here, we rewrite all to `window.xref`, which
    is where the current script reads it from.

    The page's content security policy, if any, is extended to allow the new script.

    Args:
        version_dir (Path): The version's directory
        find_js (str): The contents of Verso's find.js
    """
    page = version_dir / "find" / "index.html"
    if not page.is_file():
        return
    content = page.read_text(encoding="utf-8")
    match = re.search(r"(?:let |window\.)xref = ", content)
    if match is None:
        print(f"No cross-reference data, skipping: {page}")
        return
    _, data_end = json.JSONDecoder().raw_decode(content, match.end())
    script_start = content.rfind("<script", 0, match.start())
    script_end = content.find("</script>", data_end)
    if script_start < 0 or script_end < 0:
        print(f"Unexpected find page layout, skipping: {page}")
        return
    body_start = content.index(">", script_start) + 1
    body = (
        content[body_start : match.start()]
        + "window.xref = "
        + content[match.end() : data_end]
        + ";\n"
        + find_js
        + "\n"
    )
    new_content = extend_policy(
        content[:body_start] + body + content[script_end:], [body]
    )
    page.write_text(new_content, encoding="utf-8")
    print(f"Updated: {page}")


# The search-result snippet rendering in search-box.js: the snippet callback in highlightTextResult.
SNIPPET_START = "const highlightedSnippets = limitedSnippets.map((snippet) => {"
SNIPPET_END = re.compile(r"return elem;\s*\}\);")


def snippet_code(search_box_js):
    """Returns the start and end of the snippet rendering code in search-box.js, if present."""
    start = search_box_js.find(SNIPPET_START)
    if start < 0 or search_box_js.find(SNIPPET_START, start + 1) >= 0:
        return None
    end = SNIPPET_END.search(search_box_js, start)
    if end is None:
        return None
    return start, end.end()


def update_search_scripts(version_dir, verso_scripts):
    """
    Update a version's search scripts to Verso's current versions.

    search-highlight.js is replaced. In search-box.js, the snippet rendering for search results is
    replaced, because the rest of the file depends on the version of the search index.

    Args:
        version_dir (Path): The version's directory
        verso_scripts (dict): Mapping from filename to text content, from fetch_verso_scripts
    """
    search_dir = version_dir / "-verso-search"
    highlight = search_dir / "search-highlight.js"
    if highlight.is_file():
        highlight.write_text(verso_scripts["search-highlight.js"], encoding="utf-8")
        print(f"Replaced: {highlight}")

    box = search_dir / "search-box.js"
    if box.is_file():
        current = verso_scripts["search-box.js"]
        new_range = snippet_code(current)
        if new_range is None:
            raise Exception("Snippet rendering not found in Verso's search-box.js")
        content = box.read_text(encoding="utf-8")
        old_range = snippet_code(content)
        if old_range is None:
            print(f"Snippet rendering not found, skipping: {box}")
            return
        new_content = (
            content[: old_range[0]]
            + current[new_range[0] : new_range[1]]
            + content[old_range[1] :]
        )
        box.write_text(new_content, encoding="utf-8")
        print(f"Updated: {box}")


def update_verso_scripts(deploy_dir, verso_scripts):
    """
    Update the permalink and search scripts in every version directory.

    Args:
        deploy_dir (str): Directory containing all versions
        verso_scripts (dict): Mapping from filename to text content, from fetch_verso_scripts
    """
    for inner in Path(deploy_dir).iterdir():
        if inner.is_dir() and (inner / "index.html").is_file():
            update_find_page(inner, verso_scripts["find.js"])
            update_search_scripts(inner, verso_scripts)


# The live link code in the example script of versions built before live links became compatible
# with the Content Security Policy, from the definition of liveLinkUrlOfCodez up to pageInit.
OLD_LIVE_LINK_JS = """function liveLinkUrlOfCodez(codez) {
  if (window.metadata !== undefined && window.metadata.stable) {
    return "https://live.lean-lang.org/#project=mathlib-stable&codez=" + codez;
  }
  if (window.metadata !== undefined && window.metadata.latest) {
    return "https://live.lean-lang.org/#codez=" + codez;
  }
  return undefined;
}

function maybeShowLiveLinks() {
  if (liveLinkUrlOfCodez('') !== undefined) {
    const style = document.createElement('style');
    style.textContent = `.live-link { display: initial !important; }`;
    document.head.appendChild(style);
  }
}

function openLiveLink(codez) {
  const url = liveLinkUrlOfCodez(codez);
  if (url !== undefined) {
    window.open(url, '_blank')
  }
  else {
    // This case shouldn't be possible, because maybeShowLiveLinks returns undefined,
    // then maybeShowLiveLinks wouldn't have ever shown the links in the first place.
    // Just in case, throw up a dialog.
    alert("Don't know which version of live to use. Please report this at https://github.com/leanprover/reference-manual/issues");
  }
}
"""

# The replacement for OLD_LIVE_LINK_JS, as in Manual/Meta/Example.lean. It reads the compressed
# code from the data-live-code attribute of each link.
LIVE_LINK_JS = """function liveLinkUrl(compressedCode) {
  if (window.metadata !== undefined && window.metadata.stable) {
    return "https://live.lean-lang.org/#project=mathlib-stable&codez=" + compressedCode;
  }
  if (window.metadata !== undefined && window.metadata.latest) {
    return "https://live.lean-lang.org/#codez=" + compressedCode;
  }
  return undefined;
}

function maybeShowLiveLinks() {
  if (liveLinkUrl('') === undefined) return;
  for (const link of document.querySelectorAll('.live-link a[data-live-code]')) {
    link.href = liveLinkUrl(link.dataset.liveCode);
    link.target = '_blank';
    link.rel = 'noopener';
  }
  for (const container of document.querySelectorAll('.live-link')) {
    container.style.display = 'initial';
  }
}
"""

OLD_LIVE_LINK = re.compile(
    r'<a href="javascript:openLiveLink\(&quot;([A-Za-z0-9+/=]*)&quot;\)">'
)

CSP_META = '<meta http-equiv="Content-Security-Policy"'


def update_live_links(version_dir):
    """
    Make the live links in a version's pages work under the page's Content Security Policy.

    The Content Security Policy blocks `javascript:` URLs. In each page that has a policy, links
    that open live.lean-lang.org with a `javascript:` URL get the compressed code in a
    `data-live-code` attribute instead. The page's example script is updated to give these links
    their destinations, and the policy is extended to allow the updated script.

    Args:
        version_dir (Path): The version's directory
    """
    for page in version_dir.rglob("*.html"):
        content = page.read_text(encoding="utf-8")
        if CSP_META not in content or OLD_LIVE_LINK_JS not in content:
            continue
        scripts = []

        def update_script(match):
            body = match.group(2)
            if OLD_LIVE_LINK_JS in body:
                body = body.replace(OLD_LIVE_LINK_JS, LIVE_LINK_JS)
                scripts.append(body)
            return match.group(1) + body + match.group(3)

        new_content = re.sub(
            r"(<script>)(.*?)(</script>)", update_script, content, flags=re.S
        )
        new_content = OLD_LIVE_LINK.sub(r'<a data-live-code="\1">', new_content)
        if "javascript:openLiveLink" in new_content:
            raise Exception(f"Unexpected live link layout in {page}")
        page.write_text(extend_policy(new_content, scripts), encoding="utf-8")
        print(f"Updated live links: {page}")


# This function is the right thing to change to change the
# content of the overlays that are applied.
#
# See the README.md in this directory for more about the contract
# that should be satisfied by how overlays change over time.
def apply_overlays(deploy_dir, site_dir):
    """
    Apply desired overlays inside current directory.

    Args:
        deploy_dir (str): Directory containing all versions
        site_dir (str): The site directory for canonical URLs ("reference" or "tutorials")
    """
    latest_version = find_latest_version(deploy_dir)
    latest_stable_version = find_latest_stable_version(deploy_dir)
    print(f"overlay.py: the latest lean version is {latest_version}")
    print(f"overlay.py: the latest stable lean version is {latest_stable_version}")
    verso_js = fetch_verso_unicode_js()
    replace_unicode_js(deploy_dir, verso_js)
    update_verso_scripts(deploy_dir, fetch_verso_scripts())
    header = (
        "// This file was automatically generated by reference-manual/deploy/overlay.py"
    )
    for inner in Path(deploy_dir).iterdir():
        # Check for index.html to identify version directories
        if inner.is_dir() and (inner / "index.html").is_file():
            # Generate metadata.js only for reference manual (it has static/)
            if site_dir == "reference" and (inner / "static").is_dir():
                filename = inner / "static" / "metadata.js"
                content = f'{header}\nwindow.metadata = {{versionString: "{inner}"}};\n'
                if str(inner) == latest_version or str(inner) == "latest":
                    content += f"window.metadata.latest = true;\n"
                if str(inner) == latest_stable_version or str(inner) == "stable":
                    content += f"window.metadata.stable = true;\n"
                with open(filename, "a") as file:
                    file.write(content)
                update_live_links(inner)

            # Add appropriate metadata to every file at every version
            add_metadata(inner, str(inner), site_dir)


def deploy_overlays(deploy_dir, src_branch, tgt_branch, site_dir):
    """
    Apply desired overlays inside deploy_dir
    Args:
        deploy_dir (str): Directory that contains all versions of the site.
        This is the content we expect to find at branch `src_branch`, and
        this function modifies it in place to produce a repository state
        suitable for committing to branch `tgt_branch`.
        src_branch (str): Git branch to apply overlays to
        tgt_branch (str): Git branch to commit to
        site_dir (str): The site directory for canonical URLs ("reference" or "tutorials")
    """
    os.chdir(deploy_dir)
    # Save current git commit to restore later
    current_branch = run_git_command(["git", "branch", "--show-current"])
    try:
        if is_git_ancestor(tgt_branch, src_branch):
            raise Exception(
                f"Git merge will have bad behavior if {tgt_branch} is an ancestor of {src_branch}, try creating a vacuous commit on {tgt_branch} first."
            )
        run_git_command(["git", "switch", src_branch])

        if find_latest_version(deploy_dir) is None:
            print(f"No version directories found on {src_branch}, nothing to overlay")
            return

        print(f"Applying overlays...")
        apply_overlays(deploy_dir, site_dir)
        print(f"Creating merge commit...")
        # Add version directories and aliases (stable may not exist for RC releases)
        add_paths = ["4*", "latest"]
        if Path("stable").exists():
            add_paths.append("stable")
        run_git_command(["git", "add"] + add_paths)
        # We create the overlay commit based on src_branch...
        run_git_command(["git", "commit", "-m", "overlay.py: apply overlays"])
        # ...but we actually want to add it to the history of
        # tgt_branch. This is the moment when it is problematic
        # for tgt_branch to be an ancestor of src_branch, because then this
        # will be a no-op, despite --no-ff.
        #
        # All of this complication is due to the fact that "-s theirs" doesn't
        # exist and "-X theirs" isn't what we want.
        # (see https://stackoverflow.com/questions/4911794/git-command-for-making-one-branch-like-another/4912267#4912267 for context)
        run_git_command(
            [
                "git",
                "merge",
                "-m",
                "merge overlays",
                "--no-ff",
                "--no-edit",
                "-s",
                "ours",
                tgt_branch,
            ]
        )
        run_git_command(["git", "switch", tgt_branch])
        run_git_command(["git", "reset", "--hard", src_branch, "--"])
        run_git_command(["git", "switch", src_branch])
        # Rewind the src_branch back past the merge commit and the
        # overlay commit. This cleanup probably isn't strictly necessary
        # in prod, since we don't expect our GH Actions caller script to
        # push the src_branch, but it's helpful for testing.
        run_git_command(["git", "reset", "--hard", "HEAD^^"])
    finally:
        run_git_command(["git", "switch", current_branch])


def main():
    parser = argparse.ArgumentParser(
        description="Applies overlays to a site predeployment branch"
    )
    parser.add_argument("deploy_dir", help="Directory to operate on")
    parser.add_argument("src_branch", help="Git branch to apply overlays to")
    parser.add_argument("tgt_branch", help="Git branch to commit to")
    parser.add_argument(
        "--site-dir",
        default="reference",
        choices=["reference", "tutorials"],
        help="Site directory for canonical URLs (default: reference)",
    )

    args = parser.parse_args()

    print(
        f"Applying overlays to directory {args.deploy_dir} branch {args.src_branch} to produce {args.tgt_branch}"
    )

    deploy_overlays(args.deploy_dir, args.src_branch, args.tgt_branch, args.site_dir)


if __name__ == "__main__":
    main()
