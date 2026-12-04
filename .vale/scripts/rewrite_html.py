import os
import sys
import re
from bs4 import BeautifulSoup

section_number_pattern = re.compile(r"^\s*(\d+\.)+\s*")


def process_html_file(filepath, output_filepath):
    """Reads an HTML file, removes 'QA' from headers, and writes the result to the output path."""

    # We exclude release notes. Before
    # https://github.com/leanprover/reference-manual/pull/599 we generated one
    # block for each release notes document which had class="no-vale" on it.
    # However, it's currently not easy to add any attributes to verso parts,
    # which https://github.com/leanprover/reference-manual/pull/599 adds, hence
    # the current workaround here.
    #
    # Reconsider this if https://github.com/leanprover/verso/issues/561 is resolved.
    if "/releases/" in filepath:
        return

    with open(filepath, "r", encoding="utf-8") as file:
        soup = BeautifulSoup(file, "html.parser")

    # Simplify all header tags
    for header_tag in soup.find_all(["h1", "h2", "h3", "h4", "h5", "h6"]):
        if header_tag.contents:
            start = header_tag.contents[0]
            if start.string:
                no_num = section_number_pattern.sub("", start.string)
                header_tag.contents[0].replace_with(no_num)
        for other in header_tag.find_all(["span"], class_="permalink-widget"):
            other.decompose()
        header_tag.unwrap()

    # Simplify ordinal idiom
    for code_tag in soup.find_all("code"):
        # Check if the <code> tag is followed directly by 'th'
        if (
            code_tag.next_sibling
            and code_tag.next_sibling.string
            and code_tag.next_sibling.string.startswith("th")
        ):
            # Replace <code>XYZ</code>th with '5th'
            code_tag.replace_with("5")
        elif code_tag.attrs and 'class' in code_tag.attrs and 'hl' in code_tag['class'] and 'lean' in code_tag['class'] and 'block' in code_tag['class']:
            code_tag.decompose()
        # Inline TOML nests its text in spans, which Vale's IgnoredScopes doesn't reach
        elif code_tag.attrs and 'class' in code_tag.attrs and 'toml' in code_tag['class']:
            code_tag.decompose()
        # Inline TOML nests its text in spans, which Vale's IgnoredScopes doesn't reach
        elif (
            code_tag.attrs and "class" in code_tag.attrs and "toml" in code_tag["class"]
        ):
            code_tag.decompose()
        elif code_tag.find(True):
            # Vale ignores the text of a code element, but it checks the text
            # of elements that are nested in it.
            code_tag.string = code_tag.get_text()

    # Delete figures
    for element in soup.find_all("svg"):
        element.decompose()

    # Delete all content in error explanation pages. This comes from the lean4 repo
    # and shouldn't be linted here.
    for element in soup.find_all(class_="error-example-container"):
        in_sections = element.find_parents("section")
        if in_sections:
            in_sections[-1].decompose()

    # Delete the table of error explanations. Its summaries come from the
    # lean4 repo.
    for element in soup.find_all(id='error-explanation-table'):
        element.decompose()

    # Delete docstring content (for now)
    for element in soup.find_all(class_="namedocs"):
        element.decompose()

    # Delete the index
    for element in soup.find_all(class_="theIndex"):
        element.decompose()

    # Delete grammar specifications
    for element in soup.find_all(class_="grammar"):
        element.decompose()

    # Delete grammar specifications
    for element in soup.find_all(class_="toml-field"):
        element.decompose()

    # Delete ignored elements
    for element in soup.find_all(class_="no-vale"):
        element.decompose()

    # Delete ignored elements
    for element in soup.find_all(class_="split-toc"):
        element.decompose()

    # Delete C code
    for element in soup.find_all(class_="c"):
        element.decompose()

    # Delete SVG diagrams.
    for element in soup.find_all("svg"):
        element.decompose()

    # Delete Lean messages that are shown inline in code. They are output, not prose.
    for element in soup.find_all(class_="hover-info"):
        element.decompose()

    # Replace citations with their text
    for element in soup.find_all(class_="citation"):
        for inner in element.contents:
            inner.replace_with(inner.get_text())

    # Delete software license info
    for element in soup.find_all("section", class_="license-info"):
        element.decompose()

    # Ensure the output directory exists
    os.makedirs(os.path.dirname(output_filepath), exist_ok=True)

    # Write the modified HTML to the new output location
    with open(output_filepath, "w", encoding="utf-8") as file:
        file.write(str(soup))


def traverse_directory(source_directory, output_directory):
    """Recursively traverses source directory, processes HTML files, and writes them to output directory."""
    for root, _, files in os.walk(source_directory):
        for filename in files:
            if filename.endswith(".html") or filename.endswith(".htm"):
                filepath = os.path.join(root, filename)
                # Create the equivalent path in the output directory
                relative_path = os.path.relpath(filepath, source_directory)
                output_filepath = os.path.join(output_directory, relative_path)

                print(f"Processing {filepath} -> {output_filepath}")
                process_html_file(filepath, output_filepath)


if __name__ == "__main__":
    # Check for command-line arguments
    if len(sys.argv) != 3:
        print("Usage: python script.py <source_directory> <output_directory>")
        sys.exit(1)

    # Get source and output directories from command-line arguments
    source_directory = sys.argv[1]
    output_directory = sys.argv[2]

    if not os.path.isdir(source_directory):
        print("The provided source path is not a directory or does not exist.")
        sys.exit(1)

    traverse_directory(source_directory, output_directory)
    print("Processing complete.")
