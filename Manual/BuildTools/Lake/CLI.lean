/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

import VersoManual

import Lean.Parser.Command

import Manual.Meta

open Manual
open Verso.Genre
open Verso.Genre.Manual
open Verso.Genre.Manual.InlineLean
open Verso.Code.External (lit)


open Lean.Elab.Tactic.GuardMsgs.WhitespaceMode

#doc (Manual) "Command-Line Interface" =>
%%%
tag := "lake-cli"
%%%


```lakeHelp
Lake version 5.0.0-src (Lean version 4.38.0-nightly-2026-12-13)

USAGE:
  lake [OPTIONS] <COMMAND>

COMMANDS:
  new <name> <temp>     create a Lean package in a new directory
  init <name> <temp>    create a Lean package in the current directory
  build <targets>...    build targets
  query <targets>...    build targets and output results
  exe <exe> <args>...   build an exe and run it in Lake's environment
  samply <exe>          profile an exe with samply and demangle Lean names
  check-build           check if any default build targets are configured
  test                  test the package using the configured test driver
  check-test            check if there is a properly configured test driver
  lint                  lint the package
  check-lint            check if there is a properly configured lint driver
  clean                 remove build outputs
  shake                 minimize imports in source files
  comparator            judge a solution against a challenge
  check                 check this project against external checker(s)
  env <cmd> <args>...   execute a command in Lake's environment
  lean <file>           elaborate a Lean file in Lake's context
  update                update dependencies and save them to the manifest
  pack                  pack build artifacts into an archive for distribution
  unpack                unpack build artifacts from an distributed archive
  upload <tag>          upload build artifacts to a GitHub release
  cache                 manage the Lake cache
  script                manage and run workspace scripts
  scripts               shorthand for `lake script list`
  run <script>          shorthand for `lake script run`
  translate-config      change language of the package configuration
  serve                 start the Lean language server

BASIC OPTIONS:
  --version             print version and exit
  --help, -h            print help of the program or a command and exit
  --dir, -d=file        use the package configuration in a specific directory
  --file, -f=file       use a specific file for the package configuration
  -K key[=value]        set the configuration file option named key
  --old                 only rebuild modified modules (ignore transitive deps)
  --rehash, -H          hash all files for traces (do not trust `.hash` files)
  --update              update dependencies on load (e.g., before a build)
  --packages=file       JSON file of package entries that override the manifest
  --reconfigure, -R     elaborate configuration files instead of using OLeans
  --keep-toolchain      do not update toolchain on workspace update
  --allow-empty         accept bare builds with no default targets configured
  --no-build            exit immediately if a build target is not up-to-date
  --fail-fast           stop scheduling new build jobs after the first required failure
  --no-cache            build packages locally; do not download build caches
  --try-cache           attempt to download build caches for supported packages
  --json, -J            output JSON-formatted results (in `lake query`,
                        `lake check` and `lake comparator`)
  --text                output results as plain text (in `lake query`)
  --sandbox             run the code of the package and its dependencies
                        in a sandbox (see SANDBOX)
  --inadvisably-no-sandbox
                        run that code without a sandbox even where one was
                        asked for

OUTPUT OPTIONS:
  --quiet, -q           hide informational logs and the progress indicator
  --verbose, -v         show trace logs (command invocations) and built targets
  --ansi, --no-ansi     toggle the use of ANSI escape codes to prettify output
  --log-level=lv        minimum log level to output on success
                        (levels: trace, info, warning, error)
  --fail-level=lv       minimum log level to fail a build (default: error)
  --iofail              fail build if any I/O or other info is logged
                        (same as --fail-level=info)
  --wfail               fail build if warnings are logged
                        (same as --fail-level=warning)

SANDBOX:
  The built-in Lake sandbox can be enabled by either passing `--sandbox`
  or by setting the environment variable `LAKE_SANDBOX=1`. When enabled the
  sandbox will isolate Lake commands from most of the system and use a separate
  local cache if one is configured. Crucially, two Lake commands running in the
  sandbox in different projects may still influence each other if a local Lake
  cache is being used. The Lake cache used by the sandbox is however isolated
  from the one used by the non-sandboxed commands. Furthermore, executing an
  unsandboxed Lake command in a package that previously executed a sandboxed
  one is not secure. Using the sandbox requires having `bwrap` (bubblewrap)
  installed on Linux and nothing additional on MacOS. The is sandbox
  not supported on Windows.

  The precise guarantees of the sandbox depend on the commands being run
  as some commands require more access to the system to be sensible.

  The commands for building a package (`lake build`), executing its binaries
  (`lake exe`), running its tests (`lake test`), running the linter
  (`lake lint`) running a command in its lake environment (`lake env`),
  and running its scripts (`lake script`, `lake run`):
  - generally have read-only access to the entire file system
  - do not see the home directories, `/run`, `/var`, and `/tmp`
  - may write to `.lake` and the cache of the sandbox if configured
  - may run a dependency resolution step that is additionally able to edit
    `lean-toolchain`, `lake-manifest.json` and has network access. Note that
    this step can evaluate arbitrary code inside of `lakefile.lean` and
    potential dependencies with network access. The remaining part of the
    command does not have network access.
  Additionally, only Lean's, Lake's and a few common environment variables are
  kept.

  Updating dependencies (`lake update`) or running `lake build --update` has the
  same access as the dependency resolution step in a sandboxed build.

  Commands that are expected to interact with the package source, such as
  `lake lint --record-exceptions`, `lake shake --fix`, and
  `lake translate-config` additionally get write access to the entire package
  directory except `.git`.

  `lake new`, `lake init`, `lake cache`, `lake upload` and `lake samply` are
  not sandboxed. `lake check` and `lake comparator` have a sandbox of their
  own, which the environment cannot turn off.

  `--inadvisably-no-sandbox` and `LAKE_INADVISABLY_NO_SANDBOX=1` disable the
  sandbox and take precedence over `--sandbox` and `LAKE_SANDBOX=1`.

See `lake help <command>` for more information on a specific command.
```

Lake's command-line interface is structured into a series of subcommands.
All of the subcommands share the ability to be configured by certain environment variables and global command-line options.
Each subcommand should be understood as a utility in its own right, with its own required argument syntax and documentation.

:::paragraph
Some of Lake's commands delegate to other command-line utilities that are not included in a Lean distribution.
These utilities must be available on the `PATH` in order to use the corresponding features:

 * `git` is required in order to access Git dependencies.
 * `tar` is required to create or extract cloud build archives, and `curl` is required to fetch them.
 * `gh` is required to upload build artifacts to GitHub releases.
 * `samply` is required to record CPU profiles, together with `curl` and `gzip`.

Lean distributions include a C compiler toolchain.
:::

# Environment Variables
%%%
tag := "lake-environment"
%%%

```lakeHelp "env"
Execute a command in Lake's environment

USAGE:
  lake env [<cmd>] [<args>...]

Spawns a new process executing `cmd` with the given `args` and with
the environment set based on the detected Lean/Lake installations and
the workspace configuration (if it exists).

Specifically, this command sets the following environment variables:

  LAKE                  set to the detected Lake executable
  LAKE_HOME             set to the detected Lake home
  LEAN_SYSROOT          set to the detected Lean toolchain directory
  LEAN_AR               set to the detected Lean `ar` binary
  LEAN_CC               set to the detected `cc` (if not using the bundled one)
  LEAN_PATH             adds Lake's and the workspace's Lean library dirs
  LEAN_SRC_PATH         adds Lake's and the workspace's source dirs
  PATH                  adds Lean's, Lake's, and the workspace's binary dirs
  PATH                  adds Lean's and the workspace's library dirs (Windows)
  DYLD_LIBRARY_PATH     adds Lean's and the workspace's library dirs (MacOS)
  LD_LIBRARY_PATH       adds Lean's and the workspace's library dirs (other)

A bare `lake env` will print out the variables set and their values,
using the form NAME=VALUE like the POSIX `env` command.
```


When invoking the Lean compiler or other tools, Lake sets or modifies a number of environment variables.{index}[environment variables]
These values are system-dependent.
Invoking {lake}`env` without any arguments displays the environment variables and their values.
Otherwise, the provided command is invoked in Lake's environment.

::::paragraph
The following variables are set, overriding previous values:
:::table (align := left) -header
*
  * {envVar +def}`LAKE`
  * The detected Lake executable
*
  * {envVar}`LAKE_HOME`
  * The detected {tech}[Lake home]
*
  * {envVar}`LEAN_SYSROOT`
  * The detected Lean {tech}[toolchain] directory
*
 * {envVar}`LEAN_AR`
 * The detected Lean `ar` binary
*
  * {envVar}`LEAN_CC`
  * The detected C compiler (if not using the bundled one)
:::
::::

::::paragraph
The following variables are augmented with additional information:
:::table (align := left) -header
*
  * {envVar}`LEAN_PATH`
  * Lake's and the {tech}[workspace]'s Lean {tech}[library directories] are added.
*
  * {envVar}`LEAN_SRC_PATH`
  * Lake's and the {tech}[workspace]'s {tech}[source directories] are added.
*
  * {envVar}`PATH`
  * Lean's, Lake's, and the {tech}[workspace]'s {tech}[binary directories] are added.
    On Windows, Lean's and the {tech}[workspace]'s {tech}[library directories] are also added.
*
  * {envVar}`DYLD_LIBRARY_PATH`
  * On macOS, Lean's and the {tech}[workspace]'s {tech}[library directories] are added.
*
  * {envVar}`LD_LIBRARY_PATH`
  * On platforms other than Windows and macOS, Lean's and the {tech}[workspace]'s {tech}[library directories] are added.
:::
::::

::::paragraph
Lake itself can be configured with the following environment variables:
:::table (align := left) -header
*
  * {envVar}`ELAN_HOME`
  * The location of the {ref "elan"}[Elan] installation, which is used for {ref "automatic-toolchain-updates"}[automatic toolchain updates].

*
  * {envVar +def}`ELAN`
  * The location of the `elan` binary, which is used for {ref "automatic-toolchain-updates"}[automatic toolchain updates].
    If it is not set, an occurrence of `elan` must exist on the {envVar}`PATH`.

*
  * {envVar +def}`LAKE_HOME`
  * The location of the Lake installation.
    This environment variable is only consulted when Lake is unable to determine its installation path from the location of the `lake` executable that's currently running.
*
  * {envVar +def}`LEAN_SYSROOT`
  * The location of the Lean installation, used to find the Lean compiler, the standard library, and other bundled tools.
    Lake first checks whether its binary is colocated with a Lean install, using that installation if so.
    If not, or if {envVar +def}`LAKE_OVERRIDE_LEAN` is true, then Lake consults {envVar}`LEAN_SYSROOT`.
    If this is not set, Lake consults the {envVar +def}`LEAN` environment variable to find the Lean compiler, and attempts to find the Lean installation relative to the compiler.
    If {envVar}`LEAN` is set but empty, Lake considers Lean to be disabled.
    If {envVar}`LEAN_SYSROOT` and {envVar}`LEAN` are unset, the first occurrence of `lean` on the {envVar}`PATH` is used to find the installation.
*
  * {envVar +def}`LEAN_CC` and {envVar +def}`LEAN_AR`
  * If {envVar}`LEAN_CC` and/or {envVar}`LEAN_AR` is set, its value is used as the C compiler or `ar` command when building libraries.
    If not, Lake will fall back to the bundled tool in the Lean installation.
    If the bundled tool is not found, the value of {envVar +def}`CC` or {envVar +def}`AR`, followed by a `cc` or `ar` on the {envVar}`PATH`, are used.
*
  * {envVar +def}`LAKE_NO_CACHE`
  * If true, Lake does not use cached builds from [Reservoir](https://reservoir.lean-lang.org/) or {ref "lake-github"}[GitHub].
    This environment variable can be overridden using the {lakeOpt}`--try-cache` command-line option.

*
  * {envVar +def}`LAKE_SANDBOX`
  * If set to `1`, Lake builds and runs the workspace's code in a {ref "lake-comparator-sandbox"}[sandbox], just as with {lakeOpt}`--sandbox`.

*
  * {envVar +def}`LAKE_INADVISABLY_NO_SANDBOX`
  * If set to `1`, it overrides {lakeOpt}`--sandbox` or {envVar}`LAKE_SANDBOX`.
    The code is built and run unsandboxed.

*
  * {envVar +def}`LAKE_ARTIFACT_CACHE`
  * If true, Lake uses the artifact cache.
    This is an experimental feature.

*
  * {envVar +def}`LAKE_CACHE_KEY`
  * Defines an authentication key for the {ref "lake-cache-remote"}[remote artifact cache].
    This key is always used for {lake}`cache put`, regardless of the selected {tech}[cache service].

*
  * {envVar +def}`LAKE_CACHE_SESSION_TOKEN`
  * Defines the session token that goes with the temporary credentials in {envVar}`LAKE_CACHE_KEY`.
    An empty or blank value counts as unset.

*
  * {envVar +def}`LAKE_CACHE_ARTIFACT_ENDPOINT`
  * The base URL for the {ref "lake-cache-remote"}[remote artifact cache] used for artifact uploads.
    If set, then {envVar}`LAKE_CACHE_REVISION_ENDPOINT` must also be set.
    This environment variable is deprecated; instead, use {lakeOpt}`--service` to select a cache service.
*
  * {envVar +def}`LAKE_CACHE_REVISION_ENDPOINT`
  * The base URL for the {ref "lake-cache-remote"}[remote artifact cache] used to upload the {tech (key := "mappings file")}[input/output mappings] for each artifact.
    If set, then {envVar}`LAKE_CACHE_ARTIFACT_ENDPOINT` must also be set.
    This environment variable is deprecated; instead, use {lakeOpt}`--service` to select a cache service.

*
  * {envVar +def}`LAKE_CONFIG`
  * The path to the {ref "lake-system-config"}[system Lake configuration file].
    Defaults to `.lake/config.toml` in the user's home directory.

*
  * {envVar +def}`LAKE_CACHE_DIR`
  * The directory of the {tech (key := "local cache")}[local artifact cache].
    If it is set to the empty string, the system cache is disabled.
    If it is not set, a shared per-toolchain directory in the Elan directory is used.

*
  * {envVar +def}`LAKE_RESTORE_ARTIFACTS`
  * If true, artifacts are copied from the Lake artifact cache to the build directory instead of being used in place.
    If possible, the files are hard linked instead.

*
  * {envVar +def}`LAKE_PKG_URL_MAP`
  * If set, its value should be a JSON object that maps package names to Git URLs.
    These URLs override the URL of any dependency with that name, including transitive dependencies.

:::
::::

Lake considers an environment variable to be true when its value is `y`, `yes`, `t`, `true`, `on`, or `1`, compared case-insensitively.
It considers a variable to be false when its value is `n`, `no`, `f`, `false`, `off`, or `0`, compared case-insensitively.
If the variable is unset, or its value is neither true nor false, a default value is used.

```lean -show
-- Test the claim above
/--
info: def Lake.envToBool? : String → Option Bool :=
fun o =>
  if ["y", "yes", "t", "true", "on", "1"].contains o.toLower = true then some true
  else if ["n", "no", "f", "false", "off", "0"].contains o.toLower = true then some false else none
-/
#guard_msgs in
#print Lake.envToBool?
```

# Options

Lake's command-line interface provides a number of global options as well as subcommands that perform important tasks.
Single-character flags cannot be combined; `-HR` is not equivalent to `-H -R`.

: {lakeOptDef flag}`--version`

  Lake outputs its version and exits without doing anything else.

: {lakeOptDef flag}`--help` or {lakeOptDef flag}`-h`

  Lake outputs its version along with usage information and exits without doing anything else.
  Subcommands may be used with {lakeOpt}`--help`, in which case usage information for the subcommand is output.

: {lakeOptDef option}`--dir DIR` or {lakeOptDef option}`-d=DIR`

  Use the provided directory as location of the package instead of the current working directory.
  This is not always equivalent to changing to the directory first, because the version of `lake` indicated by the current directory's {tech}[toolchain file] will be used, rather than that of `DIR`.

: {lakeOptDef option}`--file FILE` or {lakeOptDef option}`-f=FILE`

  Use the specified {tech}[package configuration] file instead of the default.

: {lakeOptDef flag}`--old`

  Only rebuild modified modules, ignoring transitive dependencies.
  Modules that import the modified module will not be rebuilt.
  In order to accomplish this, file modification times are used instead of hashes to determine whether a module has changed.

: {lakeOptDef flag}`--rehash` or {lakeOptDef flag}`-H`

  Ignore cached file hashes, recomputing them.
  Lake uses hashes of dependencies to determine whether to rebuild an artifact.
  These hashes are cached on disk whenever a module is built.
  To save time during builds, these cached hashes are used instead of recomputing each hash unless {lakeOpt}`--rehash` is specified.

: {lakeOptDef flag}`--allow-empty`

  Accept builds that produce no output when no {tech}[default targets] are configured.

: {lakeOptDef flag}`--update`

  Update dependencies after the {tech}[package configuration] is loaded but prior to performing other tasks, such as a build.
  This is equivalent to running `lake update` before the selected command, but it may be faster due to not having to load the configuration twice.

: {lakeOptDef option}`--packages=FILE`

  Uses the specified {tech}[package overrides] file.
  Can be specified multiple times to add more overrides (with later overrides taking precedence).
  The complete set of package overrides will also include those from `.lake/package-overrides.json` (if any).
  However, the ones provided by this option take precedence.

:  {lakeOptDef flag}`--reconfigure` or {lakeOptDef flag}`-R`

  Normally, the {tech}[package configuration] file is {tech (key := "elaborator") -normalize}[elaborated] when a package is first configured, with the result cached to a {tech}[`.olean` file] that is used for future invocations until the package configuration
  Providing this flag causes the configuration file to be re-elaborated.

: {lakeOptDef flag}`--keep-toolchain`

  By default, Lake attempts to update the local {tech}[workspace]'s {tech}[toolchain file].
  Providing this flag disables {ref "automatic-toolchain-updates"}[automatic toolchain updates].

: {lakeOptDef flag}`--no-build`

  Lake exits immediately if a build target is not up-to-date, returning a non-zero exit code.

: {lakeOptDef flag}`--fail-fast`

  After the first required build job fails, Lake stops scheduling new build jobs.
  Jobs that are already running are allowed to finish.

: {lakeOptDef flag}`--no-cache`

  Instead of using available cloud build caches, build all packages locally.
  Build caches are not downloaded.

: {lakeOptDef flag}`--try-cache`

  Attempt to download build caches for supported packages.

: {lakeOptDef flag}`--sandbox`

  Configures, builds, and runs the workspace's code in Lake's {ref "lake-comparator-sandbox"}[sandbox].
  Setting the environment variable {envVar}`LAKE_SANDBOX` to `1` has the same effect.

: {lakeOptDef flag}`--inadvisably-no-sandbox`

  Overrides {lakeOpt}`--sandbox` both {envVar}`LAKE_SANDBOX`, disabling the sandbox.
  This flag also disables the sandbox that {lake}`check` and {lake}`comparator` use by default.
  Setting the environment variable {envVar}`LAKE_INADVISABLY_NO_SANDBOX` to `1` disables the sandbox that {lakeOpt}`--sandbox` requests, but does not affect {lake}`check` or {lake}`comparator`.

# Controlling Output

These options provide allow control over the {tech}[log] that is produced while building.
In addition to showing or hiding messages, a build can be made to fail when warnings or even information is emitted; this can be used to enforce a style guide that disallows output during builds.

: {lakeOptDef flag}`--quiet`, {lakeOptDef flag}`-q`

  Hides informational logs and the progress indicator.

: {lakeOptDef flag}`--verbose`, {lakeOptDef flag}`-v`

  Shows trace logs (typically command invocations) and built {tech}[targets].

:  {lakeOptDef flag}`--ansi`, {lakeOptDef flag}`--no-ansi`

  Enables or disables the use of [ANSI escape codes](https://en.wikipedia.org/wiki/ANSI_escape_code) that add colors and animations to Lake's output.

:  {lakeOptDef option}`--log-level=LV`

  Sets the minimum level of {tech}[logs] to be shown when builds succeed.
  `LV` may be `trace`, `info`, `warning`, or `error`, compared case-insensitively.
  When a build fails, all levels are shown.
  The default log level is `info`.

:  {lakeOptDef option}`--fail-level=LV`

  Sets the threshold at which a message in the {tech}[log] causes a build to be considered a failure.
  If a message is emitted to the log with a level that is greater than or equal to the threshold, the build fails.
  `LV` may be `trace`, `info`, `warning`, or `error`, compared case-insensitively; it is `error` by default.


: {lakeOptDef flag}`--iofail`

  Causes builds to fail if any I/O or other info is logged.
  This is equivalent to {lakeOpt}`--fail-level=info`.

: {lakeOptDef flag}`--wfail`

  Causes builds to fail if any warnings are logged.
  This is equivalent to {lakeOpt}`--fail-level=warning`.

# Automatic Toolchain Updates
%%%
tag := "automatic-toolchain-updates"
%%%

The {lake}`update` command checks for changes to dependencies, fetching their sources and updating the {tech}[manifest] accordingly.
By default, {lake}`update` also attempts to update the {tech}[root package]'s {tech}[toolchain file] when a new version of a dependency specifies an updated toolchain.
This behavior can be disabled with the {lakeOpt}`--keep-toolchain` flag.

:::paragraph
If multiple dependencies specify newer toolchains, Lake selects the newest compatible toolchain, if it exists.
To determine the newest compatible toolchain, Lake parses the toolchain listed in the packages' `lean-toolchain` files into four categories:

 * Releases, which are compared by version number (e.g., `v4.4.0` < `v4.8.0` and `v4.6.0-rc1` < `v4.6.0`)
 * Nightly builds, which are compared by date (e.g., `nightly-2024-01-10` < `nightly-2024-10-01`)
 * Builds from pull requests to the Lean compiler, which are incomparable
 * Other versions, which are also incomparable

Toolchain versions from multiple categories are incomparable.
If there is not a single newest toolchain, Lake will print a warning and continue updating without changing the toolchain.
:::

If Lake does find a new toolchain, then it updates the {tech}[workspace]'s `lean-toolchain` file accordingly and restarts the {lake}`update` using the new toolchain's Lake.
If {ref "elan"}[Elan] is detected, it will spawn the new Lake process via `elan run` with the same arguments Lake was initially run with.
If Elan is missing, it will prompt the user to restart Lake manually and exit with a special error code (namely, `4`).
The Elan executable used by Lake can be configured using the {envVar}`ELAN` environment variable.


# Sandboxes
%%%
tag := "lake-comparator-sandbox"
%%%

Lake supports running the majority of its commands in a sandbox on Linux and macOS.
This sandbox restricts untrusted code's access to files and the network.
{lake}`comparator` and {lake}`check` run in the sandbox by default.
*Sandboxing support for other subcommands is currently experimental* and thus requires an explicit opt-in via the {lakeOpt}`--sandbox` flag or by setting {envVar}`LAKE_SANDBOX` to `1`.

If {lakeOpt}`--inadvisably-no-sandbox` is specified, all sandboxing is summarily disabled.
Setting {envVar}`LAKE_INADVISABLY_NO_SANDBOX` to `1` disables the sandbox for other commands, but not the default sandbox used for {lake}`comparator` and {lake}`check`.

Sandboxing of commands other than {lake}`comparator` and {lake}`check` cannot be combined with {lakeOpt}`--dir` or {lakeOpt}`--file`, so Lake must be run from the appropriate {tech}[workspace].
{lake}`comparator` and {lake}`check` support {lakeOpt}`--dir` but ignore {lakeOpt}`--file`.

:::paragraph
On Linux, `bubblewrap` is used, while `sandbox-exec` is used on macOS.
The sandbox is not available on other operating systems.
The restrictions are:

* The root filesystem is read-only, so the code may use tools and libraries as usual but not modify the system.
* Home directories are hidden, so none of the invoking user's files, credentials, or caches are readable.
  On macOS, `/Volumes` is also hidden.
* For {lake}`comparator` and {lake}`check`, persistent writes are confined to the project's `.lake` directory.
  Other commands permit writes only to locations needed to carry out the command; for example, {lake}`update` may update the {tech}[manifest].
* A temporary directory that does not persist past the run is available on Linux (via `tmpfs`) and macOS (created and discarded by `lake`).
  The system's default temporary directories in `/tmp` or `/private/var/folders` are hidden from the sandbox.
* Only dependency resolution has network access, which it needs to fetch `git` dependencies.
  The build, the export, and any external checkers run without network access.
:::

Because home directories are hidden, dependencies that can be fetched only with the user's own credentials are unavailable inside the sandbox.
On Linux, all processes created by the build are terminated when it completes.
Due to limitations in sandboxing support, child processes may survive the build on macOS.

Sandboxed builds may leave artifacts in Lake's {tech}[build directory].
Later unsandboxed commands, including {lake}`exe` and {lake}`serve`, may execute code found in these artifacts.
Thus, before performing unsandboxed actions, the `.lake` directory should be deleted.
Because separate {tech (key := "local cache")}[local artifact caches] are used for sandboxed and unsandboxed builds, it's not necessary to delete the cache.

Lake updates dependencies prior to builds and in response to explicit {lake}`update` commands.
Before every sandboxed command, dependency resolution runs in a separate dedicated sandbox that has access to the network.
Dependency resolution can run arbitrary code in {ref "lake-config-lean"}[Lean-format Lake configuration files] in any package in the workspace.
If dependency resolution changes the {tech}[toolchain file] to anything other than a newer release or nightly of Lean, then the change is reverted and the command fails.
If dependency resolution fails, the sandboxed command is generally not executed; {lake}`serve` is an exception to this rule.

The commands {lake}`new`, {lake}`init`, {lake}`upload`, and {lake}`samply`, as well as the cache commands such as {lake}`cache get`, don't run in the sandbox.
The {lakeOpt}`--sandbox` flag and {envVar}`LAKE_SANDBOX` are *silently ignored* in these subcommands.
If a {tech (key := "local cache")}[local cache] is configured, sandboxed commands use a separate local cache.
Non-sandboxed commands can't be affected by sandboxed commands through this cache.
However, two sandboxed commands in different projects share caches, so they may still influence each other.


# Creating Packages

```lakeHelp "new"
Create a Lean package in a new directory

USAGE:
  lake [+<lean-version>] new <name> [<template>][.<language>]

If you are using Lake through Elan (which is standard), you can create a
package with a specific Lean version via the `+` option.

The initial configuration and starter files are based on the template:

  std                   library and executable; default
  exe                   executable only
  lib                   library only
  math-lax              library only with a Mathlib dependency
  math                  library with Mathlib standards for linting and workflows

Templates can be suffixed with `.lean` or `.toml` to produce a Lean or TOML
version of the configuration file, respectively. The default is TOML.
```

:::lake new "name [template][\".\"language]"

Running {lake}`new` creates an initial Lean package in a new directory.
This command is equivalent to creating a directory named {lakeMeta}`name` and then running {lake}`init`

:::

:::lake init "name [template][\".\"language]"

Running {lake}`init` creates an initial Lean package in the current directory.
The package's contents are based on a template, with the names of the {tech}[package], its {tech}[targets], and their {tech}[module roots] derived from the name of the current directory.

The {lakeMeta}`template` may be:

: `std` (default)

  Creates a package that contains a library and an executable.

: `exe`

  Creates a package that contains only an executable.

: `lib`

  Creates a package that contains only a library.

: `math`

  Creates a package that contains a library that depends on [Mathlib](https://github.com/leanprover-community/mathlib4).

The {lakeMeta}`language` selects the file format used for the {tech}[package configuration] file and may be `lean` or `toml` (the default).
:::

:::TODO
Example of `lake init` or `lake new`
:::

# Building and Running

```lakeHelp "build"
Build targets

USAGE:
  lake build [<targets>...] [-o <mappings>] [--package <name>]

A target is specified with a string of the form:

  [@[<package>]/][<target>|[+]<module>][:<facet>]

You can also use the source path of a module as a target. For example,

  lake build Foo/Bar.lean:o

will build the Lean module (within the workspace) whose source file is
`Foo/Bar.lean` and compile the generated C file into a native object file.

The `@` and `+` markers can be used to disambiguate packages and modules
from file paths or other kinds of targets (e.g., executables or libraries).

LIBRARY FACETS:         build the library's ...
  elabArts              elaboration artifacts (*.olean, *.ilean files)
  irArts (default)      compilation artifacts (*.ir, *.ir.sig, *.c files)
  static                static artifact (*.a file)
  shared                shared artifact (*.so, *.dll, or *.dylib file)

MODULE FACETS:          build the module's ...
  deps                  dependencies (e.g., imports, shared libraries, etc.)
  elabArts              elaboration artifacts (*.olean, *.ilean files)
  irArts (default)      compilation artifacts (*.ir, *.ir.sig, *.c files)
  olean                 OLean (binary blob of Lean data for importers)
  ilean                 ILean (binary blob of metadata for the Lean LSP server)
  c                     compiled C file
  bc                    compiled LLVM bitcode file
  c.o                   compiled object file (of its C file)
  bc.o                  compiled object file (of its LLVM bitcode file)
  o                     compiled object file (of its configured backend)
  dynlib                shared library (e.g., for `--load-dynlib`)

TARGET EXAMPLES:        build the ...
  a                     default facet(s) of target `a`
  @a                    default target(s) of package `a`
  +A                    default facet(s) of module `A`
  @/a                   default facet(s) of target `a` of the root package
  @a/b                  default facet(s) of target `b` of package `a`
  @a/+A:c               C file of module `A` of package `a`
  :foo                  facet `foo` of the root package

A bare `lake build` command will build the default target(s) of the root
package. Package dependencies are not updated during a build.

With the Lake cache enabled, Lake can track the targets the build covers
(both those up-to-date and those newly built) and write the input-to-outputs
mappings of each to a file specified by the `-o` option. By default, with `-o`,
Lake will track the targets of the root package, use `--package` to select a
different one. These mappings can then be used to upload the build artifacts
to a remote cache with `lake cache put`. This will only include the artifacts
from the covered targets. Other targets in the package will not be tracked.
```

::::lake build "[targets...] [\"-o\" mappings] [\"--package\" name]"

Builds the specified facets of the specified targets.

Each of the {lakeMeta}`targets` is specified by a string of the form:

{lakeArgs}`[["@"]package["/"]][target|["+"]module][":"facet]`

The optional {keyword}`@` and {keyword}`+` markers can be used to disambiguate packages and modules from file paths as well as executables, and libraries, which are specified by name as {lakeMeta}`target`.
If not provided, {lakeMeta}`package` defaults to the {tech}[workspace]'s {tech}[root package].
If the same target name exists in multiple packages in the workspace, then the first occurrence of the target name found in a topological sort of the package dependency graph is selected.
Module targets may also be specified by their filename, with an optional facet after a colon.

The available {tech}[facets] depend on whether a package, library, executable, or module is to be built.
They are listed in {ref "lake-facets"}[the section on facets].

When using the {ref "lake-cache-local"}[local artifact cache], the {lakeOptDef option}`-o` option saves a {tech}[mappings file] that tracks the inputs and outputs of each step in the build.
The mappings file describes the targets from one package that are included in the build, restricted to the {tech}[root package] by default.
Targets that were already up to date are included in the mappings file.
The {lakeOptDef option}`--package` option causes the named package's targets to be written to the mappings file instead of the root package's targets, which makes it possible to upload build outputs for a dependency.
Targets that are not part of the build are not tracked.
This mappings file can be used with {lake}`cache get` and {lake}`cache put` to interact with a remote cache.
The mappings file is in JSON Lines format, with one valid JSON object per line, and its filename extension is conventionally `.jsonl`.
::::

::::example "Target and Facet Specifications"

:::table
*
  - `a`
  - The {tech}[default facet](s) of target `a`
*
  - `@a`
  - The {tech}[default targets] of {tech}[package] `a`
*
  - `+A`
  -  The compilation artifacts of module `A` (because the default facet of modules is `irArts`)
*
  - `@a/b`
  - The default facet of target `b` of package `a`
*
  - `@a/+A:c`
  - The C file compiled from module `A` of package `a`
*
  - `:foo`
  - The {tech}[root package]'s facet `foo`
*
  - `A/B/C.lean:o`
  - The compiled object code for the module in the file `A/B/C.lean`
:::
::::

```lakeHelp "check-build"
Check if any default build targets are configured

USAGE:
  lake check-build

Exits with code 0 if the workspace's root package has any
default targets configured. Errors (with code 1) otherwise.

Does NOT verify that the configured default targets are valid.
It merely verifies that some are specified.

```

:::lake «check-build»
Exits with code 0 if the {tech}[workspace]'s {tech}[root package] has any {tech}[default targets] configured.
Errors (with exit code 1) otherwise.

{lake}`check-build` does *not* verify that the configured default targets are valid.
It merely verifies that at least one is specified.
:::

```lakeHelp "exe"
Build an executable target and run it in Lake's environment

USAGE:
  lake exe <exe-target> [<args>...]

ALIAS: lake exec

Looks for the executable target in the workspace (see `lake help build` to
learn how to specify targets), builds it if it is out of date, and then runs
it with the given `args` in Lake's environment (see `lake help env` for how
the environment is set up).
```

```lakeHelp "query"
Build targets and output results

USAGE:
  lake query [<targets>...]

Builds a set of targets, reporting progress on standard error and outputting
the results on standard out. Target results are output in the same order they
are listed and end with a newline. If `--json` is set, results are formatted as
JSON. Otherwise, they are printed as raw strings. Targets which do not have
output configured will be printed as an empty string or `null`.

See `lake help build` for information on and examples of targets.
```

:::lake query "[targets...]"
Builds a set of targets, reporting progress on standard error and outputting the results on standard out.
Target results are output in the same order they are listed and end with a newline.
If `--json` is set, results are formatted as JSON.
Otherwise, they are printed as raw strings.

Targets which do not have output configured will be printed as an empty string or `null`.
For executable targets, the output is the path to the built executable.

Targets are specified using the same syntax as in {lake}`build`.
:::

:::lake exe "«exe-target» [args...]" (alias := exec)

Looks for the executable target {lakeMeta}`exe-target` in the workspace, builds it if it is out of date, and then runs
it with the given {lakeMeta}`args` in Lake's environment.

See {lake}`build` for the syntax of target specifications and {lake}`env` for a description of how the environment is set up.

:::

```lakeHelp "clean"
Remove build outputs

USAGE:
  lake clean [<package>...]

If no package is specified, deletes the build directories of every package in
the workspace. Otherwise, just deletes those of the specified packages.
```

:::lake clean "[packages...]"

If no package is specified, deletes the {tech}[build directories] of every package in the workspace.
Otherwise, it just deletes those of the specified {lakeMeta}`packages`.

:::

```lakeHelp "env"
Execute a command in Lake's environment

USAGE:
  lake env [<cmd>] [<args>...]

Spawns a new process executing `cmd` with the given `args` and with
the environment set based on the detected Lean/Lake installations and
the workspace configuration (if it exists).

Specifically, this command sets the following environment variables:

  LAKE                  set to the detected Lake executable
  LAKE_HOME             set to the detected Lake home
  LEAN_SYSROOT          set to the detected Lean toolchain directory
  LEAN_AR               set to the detected Lean `ar` binary
  LEAN_CC               set to the detected `cc` (if not using the bundled one)
  LEAN_PATH             adds Lake's and the workspace's Lean library dirs
  LEAN_SRC_PATH         adds Lake's and the workspace's source dirs
  PATH                  adds Lean's, Lake's, and the workspace's binary dirs
  PATH                  adds Lean's and the workspace's library dirs (Windows)
  DYLD_LIBRARY_PATH     adds Lean's and the workspace's library dirs (MacOS)
  LD_LIBRARY_PATH       adds Lean's and the workspace's library dirs (other)

A bare `lake env` will print out the variables set and their values,
using the form NAME=VALUE like the POSIX `env` command.
```

::::lake env "[cmd [args...]]"

When {lakeMeta}`cmd` is provided, it is executed in {ref "lake-environment"}[the Lake environment] with arguments {lakeMeta}`args`.

If {lakeMeta}`cmd` is not provided, Lake prints the environment in which it runs tools.
This environment is system-specific.
::::

```lakeHelp "lean"
Elaborate a Lean file in the context of the Lake workspace

USAGE:
  lake lean <file> [-- <args>...]

Build the imports of the given file and then runs `lean` on it using
the workspace's root package's additional Lean arguments and the given args
(in that order). The `lean` process is executed in Lake's environment like
`lake env lean` (see `lake help env` for how the environment is set up).
```

:::lake lean "file [\"--\" args...]"

Builds the imports of the given {lakeMeta}`file` and then runs `lean` on it using the {tech}[workspace]'s {tech}[root package]'s additional Lean arguments and the given {lakeMeta}`args`, in that order.
The `lean` process is executed in {ref "lake-environment"}[Lake's environment].
:::

# Module Imports

```lakeHelp shake
Minimize imports in Lean source files

USAGE:
  lake shake [OPTIONS] [<MODULE>...]

Checks the current project for unused imports by analyzing generated `.olean`
files to deduce required imports and ensuring that every import contributes
some constant or other elaboration dependency.

ARGUMENTS:
  <MODULE>              A module path like `Mathlib`. All files transitively
                        reachable from the provided module(s) will be checked.
                        If not specified, uses the package's default targets.

OPTIONS:
  --force               Skip the `lake build --no-build` sanity check
  --keep-implied        Preserve imports implied by other imports
  --keep-prefix         Prefer parent module imports over specific submodules
  --keep-public         Preserve all `public` imports for API stability
  --add-public          Add new imports as `public` if they were in the
                        original public closure
  --add-downstream <MODULE>
                        Add the module as an `import` to every checked
                        module that does not reach it yet, except where
                        that would create an import cycle
  --add-public-downstream <MODULE>
                        Like `--add-downstream`, but add the module as a
                        `public import` wherever it is not reached through
                        public imports yet. As these are passed on to
                        importing modules, this adds far fewer imports.
                        Only one of these two options can be used, once
  --explain             Show which constants require each import
  --fix                 Apply suggested fixes directly to source files
  --gh-style            Output in GitHub problem matcher format

ANNOTATIONS:
  Source files can contain special comments to control shake behavior:

  * `module -- shake: keep-downstream`
    Preserves this module in all downstream modules

  * `module -- shake: keep-all`
    Preserves all existing imports in this module

  * `import X -- shake: keep`
    Preserves this specific import
```

::::lake shake "[options...] [module ...]"

Checks the current project for unused imports by analyzing generated {tech}[`.olean` files] to deduce required imports, ensuring that every import contributes some constant or other elaboration dependency.

If a {lakeMeta}`module` is specified, then it and all files that are transitively reachable from it are checked. Otherwise, the package's {tech}[default targets] are checked.

:::paragraph
Source files can contain special comments to control the behavior of {lake}`shake`:

: `module -- shake: keep-downstream`

  Preserves this module in all downstream modules.

: `module -- shake: keep-all`

  Preserves all existing imports in this module.

: `import X -- shake: keep`

  Preserves this specific import.
:::

:::paragraph
The {lakeMeta}`options` may be:

: `--force`

  Skip the `lake build --no-build` sanity check

: `--keep-implied`

  Preserve imports implied by other imports

: `--keep-prefix`

  Prefer parent module imports over specific submodules

: `--keep-public`

  Preserve all `public` imports for API stability

: `--add-public`

  Add new imports as `public` if they were in the original public closure

: `--add-downstream <MODULE>`

  Add the module as an `import` to every checked module that does not reach it yet, except where that would create an import cycle

: `--add-public-downstream <MODULE>`

  Like `--add-downstream`, but add the module as a `public import` wherever it is not reached through public imports yet.
  As these are passed on to importing modules, this adds far fewer imports.
  Only one of these two options can be used, once

: `--explain`

  Show which constants require each import

: `--fix`

  Apply suggested fixes directly to source files

: `--gh-style`

  Output in GitHub problem matcher format
:::

::::

# Challenges and External Checkers
%%%
tag := "lake-comparator"
%%%

Lake supports invoking {ref "validating-comparator"}[`comparator`] and {ref "validating-lean4checker"}[`lean4checker`] as part of {ref "validating-proofs"}[performing extra validation on proofs].
This should only be necessary in high-risk scenarios, such as proof marketplaces, high-reward competitions, or when dealing with potentially unaligned AI systems.

```lakeHelp comparator
Judge a solution against a challenge

USAGE:
  lake comparator [--config <FILE>] [--challenge-from-export <FILE>]
                  [--solution-from-export <FILE>] [--paranoid]
                  [--inadvisably-no-sandbox] [--json]

Establishes that every named theorem in a solution Lean file proves the same
statement as in a challenge Lean file, uses no axiom outside the permitted
list, and is accepted by the kernel.

Note, that comparator has no way to figure out whether the statements in
the challenge file properly correspond to the meaning intended by their author.
It can only establish that the statements as written down are correct with
a very high degree of certainty.

REQUIREMENTS:
  Comparator is only able to provide these guarantees under the following
  assumptions:
  1. Everything (transitively) imported by the challenge file is trusted.
  2. `lakefile.toml`/`lakefile.lean` and `lake-manifest.json` as well as
     all the dependencies they require are trusted.
  3. The project operates from a clean build, that is, there is no
     pre-existing `.lake` directory.
  4. The, potentially dangerous, build of the solution can be sandboxed:
     - on Linux you must have `bubblewrap` installed
     - on macOS the system provides `sandbox-exec`
     There is no sandbox for other systems, so comparator can only be safely
     used on Linux and macOS.
  5. You are not running `lake comparator` as a privileged user.
  6. The lean default kernel, or with `--paranoid` at least one of
     the used kernels, does not have a soundness issue that causes
     it to accept an incorrect proof.
  7. The solution file does not make use of unknown exploits against
     other software or hardware on the machine you are running this on.


OPTIONS:
  --config=<file>            JSON file describing the challenge (see below)
                             (default: `comparator.json` in the current
                             directory)
  --challenge-from-export=<file>
                             judge this export as the challenge, instead of
                             building and exporting `challenge_module`
  --solution-from-export=<file>
                             judge this export as the solution, instead of
                             building and exporting `solution_module`
  --paranoid                 also run all external checkers bundled with Lean
                             besides Lean's own kernel: `leanchecker-paranoid`,
                             `con-leche` and `con-ron`. `con-leche` also
                             compares the statements.
  --inadvisably-no-sandbox   disable the built-in sandbox. This can compromise
                             the result fully and is only advised for expert
                             users.
  --json                     print a JSON report of every step instead of
                             progress

CONFIGURATION:
  The challenge author writes the file and distributes it with the project, so
  that a solver need only point `lake comparator` at it:

  {
    "challenge_module": "Challenge",
    "solution_module": "Solution",
    "theorem_names": ["imo2024_p1"],
    "definition_names": [],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "external_kernels": {
      "nanoda": ["nanoda_bin"],
      "my-con-leche": {"command": ["con-leche", "--compare"], "comparer": true}
    }
  }

  `challenge_module`, `solution_module`, `theorem_names` and
  `permitted_axioms` are required; the rest may be omitted.
  `definition_names` lists the challenge's definition holes, each of which the
  challenge has to define as `sorry`.
  `permitted_axioms` is deliberately not defaulted: it is what the verdict
  means, so the challenge author states it. The three above are the ones
  `#print axioms` treats as a clean proof.

  `external_kernels` names additional checkers to run over the export, each as
  the command to execute; the solution must satisfy every one of them as well
  as Lean's own kernel. `enable_nanoda: true` is still accepted and is
  equivalent to a "nanoda" entry of ["nanoda_bin"]; name the command in
  `external_kernels` instead to run it from elsewhere.

  A kernel capable of comparing the statement can be marked as such and gets
  be handed both the challenge and the solution export as parameters. The
  kernel is expected to both check and compare the statements in one go.

EXIT CODES:
  0                     accepted
  1                     rejected: statement mismatch, forbidden axiom, kernel
                        rejection, or a build that did not succeed
  2                     could not start: the sandbox or the manifest is
                        missing, or the configuration is missing, unreadable
                        or malformed

JSON REPORT:
  With `--json` comparator only prints one final JSON report to stdout
  instead of continous progress. An example output looks as follows:

  {"version": "0.2.0",
   "sandboxed": true,
   "report":
   {"resolve_dependencies":
    {"output": {"proc": {"stdout": "", "stderr": ""}}, "judgement": "success"},
    "kernel_reports":
    {"Lean default":
     {"output": {"proc": {"stdout": "", "stderr": ""}}, "judgement": "success"}},
    "export_solution":
    {"output": {"proc": {"stdout": "", "stderr": ""}}, "judgement": "success"},
    "export_challenge":
    {"output": {"proc": {"stdout": "", "stderr": ""}}, "judgement": "success"},
    "config":
    {"theorem_names": ["comm"],
     "solution_module": "Solution",
     "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
     "definition_names": null,
     "challenge_module": "Challenge"},
    "compare_statements":
    {"comparator":
     {"output": {"str": {"string": ""}}, "judgement": "success"}},
    "check_axioms": {"output": {"str": {"string": ""}}, "judgement": "success"},
    "build_solution":
    {"output":
     {"proc":
      {"stdout": "Build completed successfully (4 jobs).\n", "stderr": ""}},
     "judgement": "success"},
    "build_challenge":
    {"output":
     {"proc":
      {"stdout": "Build completed successfully (4 jobs).\n", "stderr": ""}},
     "judgement": "success"}},
   "judgement": "accepted"}

EXPORTS:
  The `--*-from-export` options take an NDJSON export as generated by
  `leanexport` instead of building and exporting either the challenge or the
  solution. Note that this option does not check that the provided export
  matches the challenge or solution in the project this command is being run
  in. This is useful for several scenarios:
  - Using export files built in virtual machines for extra isolation.
  - Using export files built by third parties, e.g. because they require
    extensive computational resources to generate.
  - Using export files generated through means other than a standard
    `lake build`.

ENVIRONMENT:
  COMPARATOR_BWRAP      sandbox executable on Linux (default: `bwrap` on PATH)

  The exporter is always the `leanexport` of this toolchain, and deliberately
  not configurable: the export format has to match the compiler that produced
  the `.olean` files being exported.

HARDENING:
  On Linux, `comparator` uses `bwrap` for sandboxing. `/` is bound read-only and the home directories
  are then covered, so the code being judged builds against the system it expects and reads none of
  the invoking user's files. Only `.lake` is writable. Only dependency resolution has a network,
  because it has to fetch git dependencies; the build, the export and any external kernels run in an
  empty network namespace.

  On macOS, `comparator` uses `sandbox-exec` to apply a Seatbelt profile to the same effect: the
  home directories, other volumes and the temporary directories are unreadable, only `.lake` and a
  temporary directory of the run are writable, and only dependency resolution has a network. A
  profile restricts processes but does not isolate them in namespaces, so unlike on Linux, processes
  started by the code being judged are not terminated at the end of the run.
```

::::lake comparator "[\"--config=\" file] [\"--challenge-from-export=\" file] [\"--solution-from-export=\" file] [\"--paranoid\"] [\"--inadvisably-no-sandbox\"] [\"--json\"]"

Judges a solution against a {deftech}_challenge_: a trusted configuration that states which theorems must be proved and which axioms are permitted.
{lake}`comparator` establishes that every named theorem in the solution proves the same statement as the challenge, that the solution uses only permitted axioms, and that it is accepted by Lean's kernel as well as by every configured external kernel.

The current Lake workspace is considered to be the {deftech}_solution_ project: it should satisfy the specification provided by the challenge.
The solution is considered untrusted input.
Its configuration is evaluated, and its code built and exported, inside a sandbox, and its {tech}[`.olean` files] are kept out of Lake's own address space.
On Linux, the sandbox uses [`bubblewrap`](https://github.com/containers/bubblewrap), and on macOS, it uses the system's `sandbox-exec`.
The sandbox is not available on other platforms.
On Linux, the sandbox executable name is determined by the {envVar +def}`COMPARATOR_BWRAP` environment variable, defaulting to `bwrap` if this is not set.
The executable is resolved via the {envVar}`PATH`.
The export is produced by the toolchain's own `leanexport` executable, so the export format matches the compiler that produced the {tech}[`.olean` files].

The challenge author writes the {ref "lake-comparator-config"}[configuration file] in JSON format and distributes it with the challenge.
By default, the configuration is read from `comparator.json` in the current directory.
The {lakeOptDef option}`--config=FILE` option specifies a different file.

The {lakeOptDef flag}`--paranoid` flag adds every external checker that is distributed with Lean: `leanchecker-paranoid`, `con-leche`, and `con-ron`.{TODO}[Lean temporarily stopped bundling `lean4lean` and `nanoda` in lean4#16903, until they catch up with the kernel renovation (lean4#14977). When they are bundled again, restore them to this list: `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, and `con-ron`.]
With this flag, `con-leche` is used as a comparer: in addition to checking the solution, it additionally checks that the challenge and solution match.
The solution must be accepted by each of these external checkers, in addition to the configured external kernels and Lean's kernel.

:::paragraph
Rather than building and exporting the challenge and solution modules, {lake}`comparator` can judge exports in the NDJSON format produced by `leanexport`.
The {lakeOptDef option}`--challenge-from-export=FILE` option provides the challenge's export, and {lakeOptDef option}`--solution-from-export=FILE` provides the solution's.
Lake judges a provided export as-is, without relating it to the corresponding module in the workspace.
When both {lakeOpt}`--challenge-from-export` and {lakeOpt}`--solution-from-export` are provided, the workspace does not need to contain a manifest.
Some reasons to use exports include:

* Building exports on a virtual machine provides additional isolation.
* Exports can be built by a third party, such as one who has the computational resources to generate them for a very large proof.
* Exports may be generated by some means other than {lake}`build`.
:::

The {lakeOpt}`--inadvisably-no-sandbox` flag runs the build, the export, and the checkers directly, without a sandbox.
While this makes it possible to run {lake}`comparator` on platforms other than Linux or macOS, the untrusted project's code then runs with all of the invoking user's permissions, so the result is not trustworthy.
It is intended only for experts who provide isolation by other means.

The {lakeOptDef flag}`--json` flag replaces the human-readable output after each step with a single JSON report that is printed to standard output once the judgment is complete.
The report records the outcome of each step (dependency resolution, builds, exports, statement comparisons, axiom checks, and the replay of the solution by each kernel) along with the challenge configuration that was used and the overall judgment.

The exit code distinguishes an accepted solution (`0`) and a rejected one (`1`) from an environment in which the judgment could not run at all (`2`).

This command is a frontend to the [`comparator`](https://github.com/leanprover/comparator) proof-checking pipeline; {ref "validating-comparator"}[the section on validating proofs] describes the security model and the assumptions that remain.
::::

```lakeHelp check
Check this project against external checker(s)

USAGE:
  lake check [--from-export <FILE>] [--paranoid] [--inadvisably-no-sandbox]
             [--json]

Builds the default build targets, exports them, and replays the result through
the kernel, erroring on any use of non-standard axioms.

The project is untrusted input: its configuration is evaluated, and its code
built and exported, inside a sandbox, and none of its `.olean` files is ever
loaded into Lake's own address space. On Linux, `bubblewrap` is required, and
needs either unprivileged user namespaces or to be installed setuid root. On
macOS, the system's `sandbox-exec` is used. Other systems have no sandbox.

The project has to carry a `lake-manifest.json`, because dependencies are
resolved inside the sandbox and it cannot write to the project directory.
Building the project once is enough to write one.

OPTIONS:
  --from-export=<file>       check this export, instead of building and
                             exporting the project (see below)
  --paranoid                 also run all external checkers bundled with Lean
                             besides Lean's own kernel: `leanchecker-paranoid`,
                             `con-leche` and `con-ron`.
  --inadvisably-no-sandbox   disable the built-in sandbox. This can compromise
                             the result fully and is only advised for expert
                             users.
  --json                     print a JSON report of every step instead of
                             progress

EXPORTS:
  The `--from-export` option takes an NDJSON export as generated by
  `leanexport` instead of building and exporting the entire project. Note that
  using this option only establishes that the export file is accepted and
  nothing about the project this command is being run in. This is useful for
  several scenarios:
  - Using export files built in virtual machines for extra isolation.
  - Using export files built by third parties, e.g. because they require
    extensive computational resources to generate.
  - Using export files generated through means other than a standard
    `lake build`.

EXIT CODES:
  0                     every selected checker accepts the project and it uses
                        only the permitted axioms
  1                     a checker rejects it, an axiom is not permitted, or a
                        build did not succeed
  2                     could not start: the sandbox is missing, the project
                        has no `lake-manifest.json`, or it has no default
                        targets

JSON REPORT:
  With `--json` check only prints one final JSON report to stdout
  instead of continous progress. An example output looks as follows:


  {"version": "0.2.0",
   "sandboxed": true,
   "report":
   {"resolve_dependencies":
    {"output": {"proc": {"stdout": "", "stderr": ""}}, "judgement": "success"},
    "kernel_reports":
    {"Lean default":
     {"output": {"proc": {"stdout": "", "stderr": ""}}, "judgement": "success"}},
    "check_axioms":
    {"output":
     {"str": {"string": "Uses axioms: propext, Classical.choice, Quot.sound"}},
     "judgement": "success"},
    "build_report":
    {"output": {"proc": {"stdout": "", "stderr": ""}}, "judgement": "success"}},
   "judgement": "accepted"}

ENVIRONMENT:
  COMPARATOR_BWRAP      sandbox executable on Linux (default: `bwrap` on PATH)

  The exporter is always the `leanexport` of this toolchain, and deliberately
  not configurable: the export format has to match the compiler that produced
  the `.olean` files being exported.

HARDENING:
  The sandbox bounds writes and the network exactly as `lake comparator`'s
  does, and its limits apply here too. See the HARDENING section of
  `lake help comparator`.

See `lake help comparator` to judge a solution against a challenge instead.
```

::::lake check "[\"--from-export=\" file] [\"--paranoid\"] [\"--inadvisably-no-sandbox\"] [\"--json\"]"

{lake}`check` builds the {tech}[root package]'s {tech}[default targets], exports them, and replays the result through Lean's kernel.
It then reports the axioms that the checked code uses, and fails if any of them is not one of the {ref "standard-axioms"}[standard axioms].

Like {lake}`comparator`, it treats the workspace as untrusted input: it runs in the same {ref "lake-comparator-sandbox"}[sandbox] and it requires the project to have a manifest.
The sandbox requires Linux or macOS.
Unlike {lake}`comparator`, it does not use a special {ref "lake-comparator-config"}[configuration file].
Just as with {lake}`comparator`, the {lakeOpt}`--paranoid` flag requires that all the external checkers distributed with Lean accept the project, and {lakeOpt}`--inadvisably-no-sandbox` disables the sandbox.
Only expert users who are providing isolation by some other means should disable the sandbox.

The {lakeOptDef option}`--from-export=FILE` option checks an existing `leanexport` export instead of building and exporting the project, and then no manifest is needed.
This establishes only that the checkers accept the export, and says nothing about the project in the workspace.

The {lakeOptDef flag}`--json` flag replaces the human-readable output after each step with a single JSON report that is printed to standard output once the check is complete.
The report records the outcome of each step (dependency resolution, the build, the axiom check, and the replay of the export by each kernel) along with the overall judgment.

The exit code is `0` when every checker accepts the project and only standard axioms are used, `1` when a checker rejects it, a non-standard axiom is used, or a build fails, and `2` when the check could not run at all.
::::

## Requirements
%%%
tag := "lake-comparator-requirements"
%%%

:::paragraph
`comparator` establishes that each theorem in the {ref "lake-comparator-config"}[configuration] has the same statement in the challenge and the solution, that its proof in the solution uses only the permitted axioms, and that the proof is accepted by Lean's kernel.
When the {lakeOpt}`--paranoid` option is provided or when the `external_kernels` field is set in the configuration, it also ensures that external kernels accept the proof.
Some external kernels can additionally check that the challenge and the solution files match.
`comparator` is only able to provide these guarantees under the following assumptions:

1. Everything (transitively) imported by the challenge file is trusted.
   If the challenge relies on an incorrect definition or an incorrect problem statement, then an accepted proof is not very useful.

2. The Lake configuration file `lakefile.toml` or `lakefile.lean`, along with the manifest file `lake-manifest.json` and all the {tech}[dependencies] they require, is trusted.

3. The build starts from a clean state.
   There is no pre-existing `.lake` directory.

4. On Linux, `bubblewrap` is available for {ref "lake-comparator-sandbox"}[sandboxing] the build of the solution.
   On macOS, `sandbox-exec` is available.
   Building code that was written by a {tech}[malicious] actor is potentially dangerous.
   `bubblewrap` and `sandbox-exec` are only available on Linux and macOS systems; as a result, `comparator` can only be safely used on Linux and macOS.

5. {lake}`comparator` is not running as a privileged user.

6. The kernels used to check the proof do not have a soundness issue that causes them all to accept an incorrect proof.
   Some of the {ref "external-kernels"}[kernels] that are included with Lean were independently implemented, and `con-leche` has a machine-checked proof that everything it accepts has a model in set theory; using them guards against both programming errors and unknown logical issues.

7. The solution file does not make use of unknown exploits against other software or hardware on the machine on which verification is performed.
:::

## Configuration
%%%
tag := "lake-comparator-config"
%%%

:::paragraph
The challenge configuration is a JSON file that contains an object with the following keys:

: `challenge_module` (required)

  The name of the {tech}[challenge] module.

: `solution_module` (required)

  The name of the {tech}[solution] module to be checked.

: `theorem_names` (required)

  An array of theorem names.
  These theorems should be complete in the solution, but {lean}`sorry` in the challenge.

: `permitted_axioms` (required)

  An array of axiom names that are permitted in the solution.

: `definition_names`

  An array of names of definitions that should be filled out in the solution.
  In the challenge, these definitions may bind parameters, but they must have {lean}`sorry` as their entire body.
  In the solution, a use of {lean}`sorry` would result in a use of {name}`sorryAx`, which should not be a permitted axiom.

: `external_kernels`

  An object that describes external checkers.
  Each key assigns a name to the checker.
  The associated value is the command to be run, and may either be a non-empty array of strings or an object in which `command` is a non-empty array of strings and `comparer` is a Boolean.
  The first element in the command array is the executable (found via {envVar}`PATH`), and the remaining elements are its arguments.
  If the value is an object and the `comparer` field is `true`, then the checker is also used to compare the challenge and the solution.

  Each checker runs in the sandbox.
  Checkers that don't compare challenges with solutions (that is, those specified only as arrays or those where the `comparer` field is missing or `false`) are invoked with one further argument appended to the command.
  A checker whose name contains `noda` receives the path to a generated `nanoda`-style configuration file that specifies the export file and the permitted axioms, while every other checker receives the path to a file that contains the {tech}[solution]'s export.
  If the checker is a comparer, then it receives two additional arguments: the exported challenge and the exported solution.
  A checker signals acceptance by exiting successfully, and the solution must be accepted by every configured checker in addition to Lean's kernel.

: `enable_nanoda`

  A Boolean for which `true` is equivalent to an `external_kernels` entry that maps `"nanoda"` to `["nanoda_bin"]`.
  It may be `true` only when `external_kernels` is empty or omitted.
  Nanoda is not distributed with Lean, so {executable}`nanoda_bin` must be installed separately and available via {envVar}`PATH`.{TODO}[Lean temporarily stopped bundling Nanoda in lean4#16903. Remove the preceding sentence when it is bundled again.]

:::


On macOS, the profile restricts processes but does not isolate them in namespaces, so unlike on Linux, processes that the untrusted code starts are not terminated at the end of the run.

# Development Tools

Lake includes support for specifying standard development tools and workflows.
On the command line, these tools can be invoked using the appropriate `lake` subcommands.

## Tests and Linters

```lakeHelp test
Test the workspace's root package using its configured test driver

USAGE:
  lake test [-- <args>...]

A test driver can be configured by either setting the 'testDriver'
package configuration option or by tagging a script, executable, or library
`@[test_driver]`. A definition in a dependency can be used as a test driver
by using the `<pkg>/<name>` syntax for the 'testDriver' configuration option.

A script test driver will be run with the  package configuration's
`testDriverArgs` plus the CLI `args`. An executable test driver will be
built and then run like a script. A library test driver will just be built.

```

:::lake test " [\"--\" args...]"
Test the workspace's root package using its configured {tech}[test driver].

A test driver that is an executable will be built and then run with the package configuration's `testDriverArgs` plus the CLI {lakeMeta}`args`.
A test driver that is a {tech}[Lake script] is run with the same arguments as an executable test driver.
A library test driver will just be built; it is expected that tests are implemented such that failures cause the build to fail via elaboration-time errors.
:::

```lakeHelp lint
Lint the workspace's root package

USAGE:
  lake lint [OPTIONS] [<MODULE>...] [-- <args>...]

By default, runs the package's configured lint driver. If `builtinLint` is
set to `true` in the package configuration, builtin lints also run.

Builtin linting (`--builtin-lint`, `--builtin-only`, `--linters`,
`--lint-only`, or `builtinLint = true` in the package configuration) drives a
build of the targeted modules with the requested linter options enabled.
The lint driver path on its own does not trigger a build.

Which environment linters run on a declaration is determined by the linter
options in effect when that declaration was built (e.g. via `set_option` in
the source, or via `--linters`/`--lint-only` below). Both override those
options for the lint build; `--lint-only` additionally restricts the reported
output to exactly the linters its spec enables.

Positional `MODULE` arguments narrow only the builtin lints; if omitted,
the workspace's default target roots are used. The lint driver is invoked
with `lintDriverArgs` from the package config plus any arguments after
`--`; the `MODULE` list is not passed to it.

OPTIONS:
  --builtin-lint        run builtin environment and text linters
  --builtin-only        run only builtin linters, skip the lint driver
  --linters <spec>      override linter options for the lint build; <spec> is a
                        comma-separated list of linter option names, each
                        optionally prefixed with `-` to disable it. A name
                        beginning with `.` is shorthand for the `linter.`
                        prefix, so `.foo` means `linter.foo`. E.g.
                        `--linters=.foo,-linter.bar`. Repeatable; later
                        entries override earlier ones for the same linter
  --lint-only <spec>    like `--linters`, but report ONLY the linters the spec
                        positively enables, suppressing every other linter
                        (including default-on linters that are not named).
                        Expands `linter.all` and linter sets. Uses the same
                        `<spec>` syntax as `--linters`; switching between
                        `--linters` and `--lint-only` replaces the prior spec
  --record-exceptions   record each linter warning as a
                        `set_option <linter> false in` exception by editing the
                        offending source files in place, silencing the warning
                        for that declaration. Implies `--builtin-lint`.
  --code-quality        records each linter warning as a code quality check result
                        and runs the registered code quality checks.
                        Setting this flag will skip lint driver.
  --checks <mods>       comma-separated list of workspace modules providing
                        package code quality checks; they are imported
                        alongside each linted module (implies --code-quality)

A lint driver can be configured by either setting the `lintDriver` package
configuration option or by tagging a script or executable `@[lint_driver]`.
A definition in a dependency can be used as a lint driver by using the
`<pkg>/<name>` syntax for the 'lintDriver' configuration option.

A script lint driver will be run with the package configuration's
`lintDriverArgs` plus the CLI `args`. An executable lint driver will be
built and then run like a script.

```

```comment
We're intentionally leaving out --code-quality until it is more developed
```

:::lake lint "[options...] [module...] [\"--\" args...]"

By default, lint the workspace's root package using its configured lint driver.
If {tomlField Lake.PackageConfig}`builtinLint` is set to {name}`true` in the package configuration, builtin lints also run.

Positional {lakeMeta}`module` arguments narrow only the builtin lints; if omitted, the workspace's default target roots are used.
The lint driver is invoked with `lintDriverArgs` from the package config plus any arguments after `--`; the {lakeMeta}`module` list is not passed to it.

Builtin linting builds the targeted modules with the requested linter options enabled.
It is triggered by {lakeOpt}`--builtin-lint`, {lakeOpt}`--builtin-only`, {lakeOpt}`--linters`, or {lakeOpt}`--lint-only`, as well as by setting `builtinLint` to {name}`true` in the package configuration.
By contrast, running the lint driver does not automatically trigger a build of anything but the lint driver itself.

The set of {tech}[environment linters] to be run on a declaration is determined by the linter options that were in effect when that declaration was built, whether they were set by `set_option` in the source or on the command line.
Both {lakeOpt}`--linters` and {lakeOpt}`--lint-only` override those options for the lint build.

The {lakeMeta}`options` may be:

: {lakeOptDef flag}`--builtin-lint`

  Run builtin environment and text linters.

: {lakeOptDef flag}`--builtin-only`

  Run only builtin linters, skipping the lint driver.

: {lakeOptDef option}`--linters` {lakeMeta}`<spec>`

  Override linter options for the lint build.
  The {lakeMeta}`<spec>` is a comma-separated list of linter option names, each optionally prefixed with `-` to disable it.
  A name that begins with `.` is shorthand for the `linter.` prefix, so that `.foo` means `linter.foo`, as in `--linters=.foo,-linter.bar`.
  This option may be repeated; for a given linter, later entries override earlier ones.

: {lakeOptDef option}`--lint-only` {lakeMeta}`<spec>`

  Like {lakeOpt}`--linters`, but report only the linters that {lakeMeta}`<spec>` positively enables, suppressing every other linter, including default-on linters that are not named.
  `linter.all` and linter sets are expanded.
  Switching between {lakeOpt}`--linters` and {lakeOpt}`--lint-only` replaces the prior spec.

: {lakeOptDef flag}`--record-exceptions`

  Record each linter warning as a `set_option <linter> false in` exception by editing the offending source files in place, silencing the warning for that declaration.
  This implies {lakeOpt}`--builtin-lint`.

A lint driver can be configured by either setting the {tomlField Lake.PackageConfig}`lintDriver` package configuration option or by tagging a script or executable with the {attrs}`@[lint_driver]` attribute.
A definition in a dependency can be used as a lint driver by using the `<pkg>/<name>` syntax for the {tomlField Lake.PackageConfig}`lintDriver` configuration option.

A script lint driver will be run with the package configuration's {tomlField Lake.PackageConfig}`lintDriverArgs` plus the CLI {lakeMeta}`args`.
An executable lint driver will be built and then run like a script.
:::

```lakeHelp "check-test"
Check if there is a properly configured test driver

USAGE:
  lake check-test

Exits with code 0 if the workspace's root package has a properly
configured lint driver. Errors (with code 1) otherwise.

Does NOT verify that the configured test driver actually exists in the
package or its dependencies. It merely verifies that one is specified.

```

:::lake «check-test»

Check if there is a properly configured test driver

Exits with code 0 if the workspace's root package has a properly
configured lint driver. Errors (with code 1) otherwise.

Does NOT verify that the configured test driver actually exists in the
package or its dependencies. It merely verifies that one is specified.

This is useful for distinguishing between failing tests and incorrectly configured packages.
:::

```lakeHelp "check-lint"
Check if there is a properly configured lint driver

USAGE:
  lake check-lint

Exits with code 0 if the workspace's root package has a properly
configured lint driver. Errors (with code 1) otherwise.

Does NOT verify that the configured lint driver actually exists in the
package or its dependencies. It merely verifies that one is specified.

```

:::lake «check-lint»
Check if there is a properly configured lint driver

Exits with code 0 if the workspace's root package has a properly
configured lint driver. Errors (with code 1) otherwise.

Does NOT verify that the configured lint driver actually exists in the
package or its dependencies. It merely verifies that one is specified.

This is useful for distinguishing between failing lints and incorrectly configured packages.
:::

## Profiling

```lakeHelp samply
Profile an executable target with samply and demangle Lean names

USAGE:
  lake samply [OPTIONS] <exe-target> [-- [<samply-args>...] [-- <exe-args>...]]

Builds the executable target, records a CPU profile using samply, symbolicates
the raw addresses, demangles Lean compiler names, and writes a Firefox Profiler
JSON file.

OPTIONS:
  -o FILE               output path (default: ./profile-demangled.json.gz)
  --raw                 save the raw profile without serving (default: ./profile-raw.json.gz)
  --no-serve            write output file and exit without serving it

Anything after `--` is forwarded verbatim to `samply record`. An inner `--`
separates samply's own flags from the profiled executable's arguments, e.g.:

  lake samply mergeSort                          # no samply or exe args
  lake samply mergeSort -- --rate 2000           # only samply args
  lake samply mergeSort -- -- 10                 # only exe args
  lake samply mergeSort -- --rate 2000 -- 10     # both

Run `samply record --help` to see samply's flags.

REQUIREMENTS:
  samply                cargo install samply
  curl, gzip            standard on most Linux/macOS systems

Open the output file in Firefox Profiler at https://profiler.firefox.com/from-file/
```

:::lake samply "[options...] «exe-target» [\"--\" [«samply-args»...] [\"--\" «exe-args»...]]"

Builds the executable target {lakeMeta}`exe-target` and runs it under the `samply` profiler.
The resulting profile is post-processed to resolve addresses and the internal C symbol names generated by the Lean compiler (referred to as {deftech}_mangled_ names), replacing them with their original names in the source code.
This profile is saved as a Firefox Profiler JSON file, and `samply` serves it using [the Firefox Profiler](https://profiler.firefox.com/from-file/).

See {lake}`build` for the syntax of target specifications.

Arguments after `--` are forwarded verbatim to `samply record`.
When a second `--` is present, it separates samply's own flags from the arguments that are passed to the profiled executable.
`samply record --help` describes samply's flags.

The {lakeMeta}`options` may be:

: {lakeOptDef option}`-o` {lakeMeta}`file`

  Writes the profile to {lakeMeta}`file` instead of `./profile-demangled.json.gz`.

: {lakeOptDef flag}`--raw`

  Saves the raw profile to `./profile-raw.json.gz`, without demangling or serving it.

: {lakeOptDef flag}`--no-serve`

  Writes the output file and exits, without serving it.

:::

## Scripts

```lakeHelp script
Manage Lake scripts

USAGE:
  lake script <COMMAND>

COMMANDS:
  list                  list available scripts
  run <script>          run a script
  doc <script>          print the docstring of a given script

See `lake script help <command>` for more information on a specific command.
```

```lakeHelp scripts
List available scripts

USAGE:
  lake script list

ALIAS: lake scripts

This command prints the list of all available scripts in the workspace.
```

:::lake script list (alias := scripts)
Lists the available {ref "lake-scripts"}[scripts] in the workspace.
:::

```lakeHelp run
Run a script

USAGE:
  lake script run [[<package>/]<script>] [<args>...]

ALIAS: lake run

This command runs the `script` of the workspace (or the specific `package`),
passing `args` to it.

A bare `lake run` command will run the default script(s) of the root package
(with no arguments).
```

:::lake script run "[[package\"/\"]script [args...]]" (alias := run)
This command runs the {lakeMeta}`script` of the workspace (or the specified {lakeMeta}`package`),
passing {lakeMeta}`args` to it.

A bare {lake}`run` command will run the default script(s) of the root package(with no arguments).
:::

:::lake script doc "script"
Prints the documentation comment for {lakeMeta}`script`.
:::



## Language Server

```lakeHelp serve
Start the Lean language server

USAGE:
  lake serve [-- <args>...]

Run the language server of the Lean installation (i.e., via `lean --server`)
with the package configuration's `moreServerArgs` field and `args`.

```

:::lake serve "[\"--\" args...]"
Runs the Lean language server in the workspace's root project with the {tech}[package configuration]'s `moreServerArgs` field and {lakeMeta}`args`.

This command is typically invoked by editors or other tooling, rather than manually.
:::

# Dependency Management

```lakeHelp update
Update dependencies and save them to the manifest

USAGE:
  lake update [<package>...]

ALIAS: lake upgrade

Updates the Lake package manifest (i.e., `lake-manifest.json`),
downloading and upgrading packages as needed. For each new (transitive) git
dependency, the appropriate commit is cloned into a subdirectory of
`packagesDir`. No copy is made of local dependencies.

If a set of packages are specified, said dependencies are upgraded to
the latest version compatible with the package's configuration (or removed if
removed from the configuration). If there are dependencies on multiple versions
of the same package, the version materialized is undefined.

A bare `lake update` will upgrade all dependencies.
```

:::lake update "[packages...]"
Updates the Lake package {tech}[manifest] (i.e., `lake-manifest.json`), downloading and upgrading packages as needed.
For each new (transitive) {tech}[Git dependency], the appropriate commit is cloned into a subdirectory of the workspace's {tech}[package directory].
No copy is made of local dependencies.

If a set of packages {lakeMeta}`packages` is specified, then these dependencies are upgraded to the latest version compatible with the package's configuration (or removed if removed from the configuration).
If there are dependencies on multiple versions of the same package, an arbitrary version is selected.

A bare {lake}`update` will upgrade all dependencies.
:::

# Packaging and Distribution

```lakeHelp "upload"
Upload build artifacts to a GitHub release

USAGE:
  lake upload <tag>

Packs the root package's `buildDir` into a `tar.gz` archive using `tar` and
then uploads the asset to the pre-existing GitHub release `tag` using `gh`.
```

:::lake upload "tag"
Packs the root package's `buildDir` into a `tar.gz` archive using `tar` and then uploads the asset to the pre-existing [GitHub](https://github.com) release {lakeMeta}`tag` using [`gh`](https://cli.github.com/).
Other hosts are not yet supported.
:::

## Cached Cloud Builds

*These commands are still experimental.*
They are likely change in future versions of Lake based on user feedback.
Packages that use Reservoir cloud build archives should enable the {tomlField Lake.PackageConfig}`platformIndependent` setting.

```lakeHelp "pack"
Pack build artifacts into an archive for distribution

USAGE:
  lake pack [<file.tgz>]

Packs the root package's `buildDir` into a gzip tar archive using `tar`.
If a path for the archive is not specified, creates an archive in the package's
Lake directory (`.lake`) named according to its `buildArchive` setting.

Does NOT build any artifacts. It just packs the existing ones.
```

:::lake pack "[archive.tar.gz]"
Packs the root package's {tech}[build directory] into a gzipped tar archive using `tar`.
If a path for the archive is not specified, the archive in the package's Lake directory (`.lake`) and named according to its `buildArchive` setting.
This command does not build any artifacts: it only archives what is present.
Users should ensure that the desired artifacts are present before running this command.
:::

```lakeHelp "unpack"
Unpack build artifacts from a distributed archive

USAGE:
  lake unpack [<file.tgz>]

Unpack build artifacts from the gzip tar archive `file.tgz` into the root
package's `buildDir`. If a path for the archive is not specified, uses the
the package's `buildArchive` in its Lake directory (`.lake`).
```

:::lake unpack "[archive.tar.gz]"
Unpacks the contents of the gzipped tar archive {lakeMeta}`archive.tgz` into the root package's {tech}[build directory].
If {lakeMeta}`archive.tgz` is not specified, the package's `buildArchive` setting is used to determine a filename, and the file is expected in package's Lake directory (`.lake`).
:::


# Local Caches
%%%
tag := "lake-cli-cache"
%%%

{lake}`cache get`, {lake}`cache put`, and {lake}`cache add` are used to interact with remote cache servers.
These commands are *experimental*, and are only useful if the {ref "lake-cache-local"}[local cache] is enabled.

These commands can be configured to use a {deftech}[cache scope], which is a server-specific identifier for a set of build outputs for a package.
On Reservoir, scopes are currently identical with GitHub repositories, but may include toolchain and platform information in the future.
Other remote caches may use any scope scheme that they want.
Cache scopes are specified using the {lakeOptDef option}`--scope=` option.
Cache scopes are not identical to the scopes used to require packages from Reservoir.

```lakeCacheHelp
Manage the Lake cache

USAGE:
  lake cache <COMMAND>

COMMANDS:
  get [<mappings>]      download build outputs into the local Lake cache
  put <mappings>        upload build outputs to a remote cache
  add <mappings>        add input-to-output mappings to the Lake cache
  clean                 removes ALL from the local Lake cache
  services              print configured remote cache services

STAGING COMMANDS:
  stage <map> <dir>     copy build outputs from the cache to a directory
  unstage <dir>         cache build outputs from a staging directory
  put-staged <dir>      upload build outputs from a staging directory

See `lake cache help <command>` for more information on a specific command.
```

```lakeCacheHelp get
Download build outputs from a remote service into the Lake cache

USAGE:
  lake cache get [<mappings>]

OPTIONS:
  --max-revs=<n>                  backtrack up to n revisions (default: 100)
  --rev=<commit-hash>             lookup artifacts only for set revision
  --package=<name>                fetch outputs for set package
  --service=<name>                fetch outputs from set cache service
  --scope=<remote-scope>          verbatim scope for a custom endpoint
  --repo=<github-repo>            GitHub repository of the package or its fork
  --platform=<target-triple>      without --scope, set the platform
  --toolchain=<name>              without --scope, set the toolchain
  --mappings-only                 only download mappings, delay artifacts
  --force-download                redownload existing files
  --max-transfers=<n>             parallelize up to n artifacts (default: 100)

Downloads build outputs for packages in the workspace from a remote cache
service. The cache service used can be specified via the `--service` option.
Otherwise, Lake will use the configured default or, if none, Reservoir. See
`lake cache services` for more information on how to configure services.

If an input-to-outputs mappings file, `--scope`, `--repo`, or `--package`
is provided, Lake will download outputs for a single package (by default,
without `--package`, the workspace root). Otherwise (e.g., on a bare
`lake cache get`), Lake will download outputs for each package in the
workspace (in order). For a multi-package `get`, if a package has configured
a `downloadCacheService`, that service will be used. Otherwise, by default,
Lake uses Reservoir. Packages without a `downloadCacheService` that are not
Reservoir dependencies will be skipped.

To determine what to download, Lake searches for input-to-output mappings for
a given build of a package via the cache service. This mapping is identified
by a Git revision and prefixed with a scope derived from the package's name,
GitHub repository, Lean toolchain, and current platform. The specifics can be
customized using options.

For Reservoir, setting `--repo` will cause Lake to lookup outputs for the
package by a repository name, rather than the package's. This can be used to
download outputs for a fork of the Reservoir package (if such artifacts are
available). The `--platform` and `--toolchain` options can be used to download
artifacts for a different platform/toolchain configuration than Lake detects.
For a custom endpoint, the full prefix Lake uses can be set via `--scope`.

If `--rev` is not set, Lake uses the package's current revision to lookup
artifacts. If no mappings are found, Lake will backtrack the Git history up to
`--max-revs`, looking for a revision with mappings. If `--max-revs` is 0, Lake
will search the repository's entire history (or as far as Git will allow).

By default, Lake will download both the input-to-output mappings and the
output artifacts for a package. By using `--mappings-only`, Lake will only
download the mappings and delay downloading artifacts until they are needed.

If a download for an artifact fails or the download process for a whole
package fails, Lake will report this and continue on to the next. Once done,
if any download failed, Lake will exit with a nonzero status code.
```

::::lake cache get "[mappings] [\"--max-revs=\" cn] [\"--rev=\" «commit-hash»] [\"--package=\" «name»] [\"--service=\" «name»] [\"--repo=\" «github-repo»] [\"--platform=\" «target-triple»] [\"--toolchain=\"«name»] [\"--scope=\" «remote-scope»] [\"--mappings-only\"] [\"--force-download\"] [\"--max-transfers=\" n]"
Downloads build outputs for packages in the workspace from a remote cache service to the local Lake {tech (key:="local cache")}[artifact cache].
The cache service used can be specified via the {lakeOpt}`--service` option.
Otherwise, Lake will use the system default, or, if none is configured, Reservoir.
See {lake}`cache services` for more information on how to configure services.

:::paragraph
The cache service used can be specified via the {lakeOpt}`--service` option.
Otherwise, Lake will use the system default, or, if none is configured, Reservoir.
The service may be any of the following:
* `reservoir`
* a service {ref "lake-config-cache-services"}[provided by a dependency]
* a service configured through the {ref "lake-system-config"}[Lake system configuration] (see {lake}`cache services` for details).
:::


By default, Lake will use Reservoir to download outputs for each package in the root's dependency tree in order.
Non-Reservoir dependencies will be skipped.
If an input-to-outputs {lakeMeta}`mappings` file, a {lakeMeta}`remote-scope`, or a {lakeMeta}`github-repo` is provided, Lake will instead download build outputs for the root package.
In either case, {lakeOpt}`--package` restricts the download to the outputs of the named package.

For Reservoir, setting {lakeOpt}`--repo` will cause Lake to look up outputs for the package by a repository name, rather than the package's.
This can be used to download outputs for a fork of the Reservoir package (if such artifacts are available).
The {lakeOpt}`--platform` and {lakeOpt}`--toolchain` options can be used to download artifacts for a different platform/toolchain configuration than Lake detects.
For a custom endpoint, the full prefix Lake uses can be set via {lakeOpt}`--scope`.

If `--rev` is not set, Lake uses the package's current revision to look up artifacts.
Lake will download the artifacts for the most recent commit with available mappings.
It will backtrack up to {lakeOptDef option}`--max-revs`, which defaults to 100.
If set to 0, Lake will search the repository's whole history, or as far back as Git will allow.

By default, Lake will download both the input-to-output mappings and the output artifacts for packages.
Using {lakeOptDef option}`--mappings-only` will cause Lake to only download the mappings and delay downloading artifacts until they are needed.
Using {lakeOptDef option}`--force-download` will redownload existing files.
Lake transfers up to 100 artifacts in parallel, and {lakeOptDef option}`--max-transfers` sets a different limit.

While downloading, Lake will continue on when a download for an artifact fails or if the download process for a whole package fails.
However, it will report this and exit with a nonzero status code in such cases.
::::


```lakeCacheHelp put
Upload build outputs from the Lake cache to a remote service

USAGE:
  lake cache put <mappings>

OPTIONS:
  --package=<name>                upload for set package
  --service=<name>                upload to set cache service
  --scope=<remote-scope>          upload under set scope verbatim
  --repo=<github-repo>            scope w/ repository + toolchain & platform
  --toolchain=<name>              without --scope, sets the toolchain
  --platform=<target-triple>      without --scope, sets the platform
  --force-overwrite               overwrite artifacts already in the bucket
  --max-transfers=<n>             parallelize up to n artifacts (default: 100)

Uploads the input-to-output mappings contained in the specified file along
with the corresponding output artifacts to a remote cache. The cache service
used can be specified via the `--service` option. If not specified, Lake will
use the system default, or error if none is configured. See the help page of
`lake cache services` for more information on how to configure services.

Files are uploaded using the AWS Signature Version 4 authentication protocol
via `curl`. Thus, the service should generally be an S3-compatible bucket.
The authentication key is set via the `LAKE_CACHE_KEY` environment variable.
With temporary credentials, `LAKE_CACHE_KEY` holds the temporary key, and
the `LAKE_CACHE_SESSION_TOKEN` environment variable holds their session token.

Since Lake does not currently use cryptographically secure hashes for
artifacts and outputs, uploads to a multi-package cache are prefixed with a
scope to avoid clashes. This is controlled by `--scope` or `--repo`.
With `--repo`, Lake will produce a scope by augmenting the repository with
toolchain and platform information as it deems necessary. With `--scope`,
Lake will use the specified scope verbatim.

Artifacts are uploaded to the artifact endpoint with a file name derived
from their Lake content hash and, in a multi-package cache, prefixed by
the repository or scope. Unless `--force-overwrite` is specified, Lake does
not overwrite any artifact that already exists in the bucket.
The mappings file is uploaded to the revision endpoint with a file name derived
from the package's current Git revision (and prefixed by the full scope), and
overwrites any existing file. As such, the command will warn if the work tree
currently has changes.
```

::::lake cache put "mappings [\"--package=\" «name»] [\"--service=\" «name»] [\"--scope=\" «remote-scope»] [\"--repo=\" «github-repo»] [\"--force-overwrite\"] [\"--toolchain=\" «name»] [\"--platform=\" «target-triple»] [\"--max-transfers=\" n]"
Uploads the input-to-outputs mappings contained in the specified file along with the corresponding output artifacts to a remote cache.
By default, the outputs are uploaded for the {tech}[root package].
The option {lakeOpt}`--package` specifies a different package in the workspace.
Together with the {lakeOpt}`--package` option of {lake}`build`, this makes it possible to upload the build outputs of a dependency.
Artifacts that already exist in the cache are not overwritten unless the {lakeOpt}`--force-overwrite` flag is specified.
By default, Lake uploads up to 100 artifacts in parallel.
Use the {lakeOpt}`--max-transfers` option specifies a different limit.

The cache service used can be specified via the {lakeOpt}`--service` option.
If not specified, Lake will use the system default, or error if none is configured.
See {lake}`cache services` for more information on how to configure services.

Files are uploaded using the AWS Signature Version 4 authentication protocol via `curl`.
Thus, the service should generally be an S3-compatible bucket.
The authentication key is set via the {envVar}`LAKE_CACHE_KEY` environment variable.
With temporary credentials, {envVar}`LAKE_CACHE_KEY` holds the temporary key, and the {envVar}`LAKE_CACHE_SESSION_TOKEN` environment variable holds their session token.

Temporary credentials, to be sent in the `x-amz-security-token` header, may be set in the {envVar +def}`LAKE_CACHE_SESSION_TOKEN` environment variable.
This header is not sent if {envVar}`LAKE_CACHE_SESSION_TOKEN` is unset or empty.

Since Lake does not currently use cryptographically secure hashes for artifacts and outputs, uploads to the cache are prefixed with a scope to avoid clashes.
The scope is controlled by the following options:

:::table -header
*
  * {lakeOpt}`--scope`{lit}`=`{lakeMeta}`<remote-scope>`
  * Uses the provided scope {lakeMeta}`<remote-scope>` verbatim
*
  * {lakeOptDef option}`--repo`{lit}`=`{lakeMeta}`<github-repo>`
  * Uses the repository, toolchain, and platform as a scope
*
  * {lakeOptDef option}`--toolchain`{lit}`=`{lakeMeta}`<name>`
  * With {lakeOpt}`--repo`, sets the toolchain
*
  * {lakeOptDef option}`--platform`{lit}`=`{lakeMeta}`<target-triple>`
  * With {lakeOpt}`--repo`, sets the platform
:::

With {lakeOpt}`--repo`, Lake will produce a scope by augmenting the repository with toolchain and platform information as it deems necessary.
With {lakeOpt}`--scope`, Lake will use the specified scope verbatim.

Artifacts are uploaded to the artifact endpoint with a file name derived from their Lake content hash (and prefixed by the repository or scope).
Artifacts that already exist in the bucket are not overwritten unless {lakeOpt}`--force-overwrite` is specified.
The mappings file is uploaded to the revision endpoint with a file name derived from the package's current Git revision (and prefixed by the full scope), and it overwrites any existing file.
As such, the command will warn if the work tree currently has changes.
::::

```lakeCacheHelp add
Add input-to-output mappings to the Lake cache

USAGE:
  lake cache add <mappings>

OPTIONS:
  --package=<name>                add mappings to set package
  --service=<name>                cache service to fetch from on demand
  --scope=<remote-scope>          the prefix of artifacts within the service
  --repo=<github-repo>            for Reservoir, a GitHub repository scope
  --no-overwrite                  do not overwrite existing mappings

Reads a list of input-to-output mappings from the provided file and adds
them to the local Lake cache. Mappings already in the cache are overwritten
unless `--no-overwrite` is specified. Mappings are added for the root package
unless `--package` is specified.

If `--service` is provided, the output artifacts can then be fetched lazily
from that service during a Lake build. The service must either be `reservoir`
or be configured through the Lake system configuration (see the help page of
`lake cache services` for details).

Since Lake does not currently use cryptographically secure hashes for
artifacts and outputs, artifacts in a multi-package cache service are prefixed
with a scope to avoid clashes. For Reservoir, this scope can either be a
package (set via `--scope`) or a repository (set via `--repo`). For S3
services, both options are synonymous.
```

::::lake cache add "mappings [\"--package=\" «name»] [\"--service=\" «name»] [\"--scope=\" «remote-scope»] [\"--repo=\" «github-repo»] [\"--no-overwrite\"]"
Reads a list of input-to-output mappings from the provided file and adds them to the local Lake cache.
Mappings already in the cache are overwritten unless {lakeOptDef flag}`--no-overwrite` is specified.
The mappings are added for the root package unless {lakeOpt}`--package` is specified.

:::paragraph
If {lakeOpt}`--service` is provided, the output artifacts can then be fetched lazily from that service during a Lake build.
The service may be any of the following:
* `reservoir`
* a service {ref "lake-config-cache-services"}[provided by a dependency]
* a service configured through the {ref "lake-system-config"}[Lake system configuration] (see {lake}`cache services` for details).
:::


Since Lake does not currently use cryptographically secure hashes for artifacts and outputs, artifacts in a cache service are prefixed with a scope to avoid clashes.
For Reservoir, this scope can either be a package (set via {lakeOpt}`--scope`) or a repository (set via {lakeOpt}`--repo`).
For S3 services, both options are synonymous.
::::

```lakeCacheHelp clean
Removes ALL files from the local Lake cache

USAGE:
  lake cache clean

Deletes the configured Lake cache directory. If a workspace configuration
exists, this will delete the cache directory it uses. Otherwise, it will
delete the default Lake cache directory for the system.
```

:::lake cache clean
Deletes the configured Lake {tech (key:="local cache")}[artifact cache] directory.
If a workspace configuration exists, this will delete the cache directory it uses.
Otherwise, it will delete the default Lake cache directory for the system.
:::

```lakeCacheHelp services
Print configured remote cache services

USAGE:
  lake cache services

Prints the name of each configured remote cache services (one per line).
Additional services can be added by modifying the system Lake configuration
or by declaring them in a package configuration file with `cache_service`.
The exact location of the system configuration file is system dependent and can
be set by `LAKE_CONFIG`, but it is usually located at `~/.lake/config.toml`.

A system configuration of the cache could look something like the following:

  cache.defaultService = "my-s3"
  cache.defaultUploadService = "my-s3"

  [[cache.service]]
  name = "my-s3"
  kind = "s3"
  artifactEndpoint = "https://my-s3.com/a0"
  revisionEndpoint = "https://my-s3.com/r0"
  hasPackageScopes = true

If no `cache.defaultService` is configured, Lake will use Reservoir by default.
If `hasPackageScopes = true` (the default), the service is a multi-package
cache and requires `--scope` or `--repo` for uploads and downloads. Otherwise,
it is assumed to hold a single package and does not accept the options.
```

::::lake cache services
Prints the name of each configured remote cache service (one per line).
Services may be {ref "lake-config-cache-services"}[added by the package configuration or by dependencies].
They can also be added by modifying the {ref "lake-system-config"}[system Lake configuration file], which is usually located at `~/.lake/config.toml` but can be set via the {envVar}`LAKE_CONFIG` environment variable.

:::paragraph
The configuration of the system cache could look something like the following:
```toml -link
cache.defaultService = "my-s3"
cache.defaultUploadService = "my-s3"

[[cache.service]]
name = "my-s3"
kind = "s3"
artifactEndpoint = "https://my-s3.com/a0"
revisionEndpoint = "https://my-s3.com/r0"
```
If no `cache.defaultService` is configured, Lake will use Reservoir by default.
:::
::::

```lakeCacheHelp stage
Copy build outputs from the cache to a staging directory

USAGE:
  lake cache stage <mappings> <staging-directory> [--force-overwrite]

Creates the staging directory and copies the mappings file to it. Then,
it copies all artifacts described within the mappings file from the cache to
the staging directory. Artifacts in the staging directory are not overwritten
unless `--force-overwrite` is specified. Errors if any of the artifacts
described cannot be found in the cache.
```

::::lake cache stage "mappings «staging-directory» [\"--force-overwrite\"]"
Creates {lakeMeta}`staging-directory` and copies the {lakeMeta}`mappings` file to it.
After this, it copies all artifacts described within the mappings file from the cache to the
staging directory.
Artifacts already in the staging directory are not overwritten unless {lakeOptDef flag}`--force-overwrite` is specified.
It is an error if any of the artifacts described cannot be found in the cache.
::::

```lakeCacheHelp unstage
Cache build outputs from a staging directory

USAGE:
  lake cache unstage <staging-directory> [--force-overwrite]

Copies the mappings and artifacts stored in staging directory (e.g., via
`lake cache stage`) back into the cache.

Reads the mappings file located at `outputs.jsonl` within the staging
directory and writes the mappings to the Lake cache. Then, it copies the
described artifacts from the staging directory into the cache. Mappings and
artifacts already in the cache are not overwritten unless `--force-overwrite`
is specified.
```

::::lake cache unstage "«staging-directory» [\"--force-overwrite\"]"

Copies the mappings and artifacts stored in {lakeMeta}`staging-directory` (e.g., via {lake}`cache stage`) back into the cache.

Reads the mappings file located at `outputs.jsonl` within the staging
directory and writes the mappings to the Lake cache. Then, it copies the
described artifacts from the staging directory into the cache.
Mappings and artifacts already in the cache are not overwritten unless {lakeOpt}`--force-overwrite` is specified.
::::


```lakeCacheHelp "put-staged"
Upload build outputs from a staging directory to a remote service

USAGE:
  lake cache put-staged <staging-directory>

OPTIONS:
  --rev=<commit-hash>             upload for set revision
  --service=<name>                upload to set cache service
  --scope=<remote-scope>          upload under set scope verbatim
  --repo=<github-repo>            scope w/ repository + toolchain & platform
  --toolchain=<name>              without --scope, set the toolchain
  --platform=<target-triple>      without --scope, set the platform
  --force-overwrite               overwrite artifacts already in the bucket
  --max-transfers=<n>             parallelize up to n artifacts (default: 100)

Works like `lake cache put` but uploads outputs from the staging directory
instead of the Lake cache.

Does not configure the workspace and thus does not execute arbitrary user
code. However, because of this, the package's platform and toolchain settings
will not be automatically detected for `--repo` and must be specified manually
via `--platform` and `--toolchain` (if needed). Similarly, the source revision
the outputs correspond to must be manually specified via `--rev`.
```

::::lake cache «put-staged» "«staging-directory» \"--rev=\" «commit-hash» [\"--service=\" «name»] [\"--scope=\" «remote-scope»] [\"--repo=\" «github-repo»] [\"--force-overwrite\"] [\"--toolchain=\" «name»] [\"--platform=\" «target-triple»] [\"--max-transfers=\" n]"
Uploads the mappings and artifacts stored in {lakeMeta}`staging-directory` (e.g., via {lake}`cache stage`) to a remote service.
This works like {lake}`cache put`, except that the outputs are taken from the staging directory rather than from the Lake {tech (key:="local cache")}[artifact cache].

This command does not configure the workspace, so it does not execute arbitrary user code.
As a result, the package's platform and toolchain settings are not detected automatically for {lakeOpt}`--repo`, and they must be specified with {lakeOpt}`--platform` and {lakeOpt}`--toolchain` if they are needed.

The Git revision that the outputs correspond to must be specified with {lakeOptDef option}`--rev`.
As with {lake}`cache put`, {lakeOpt}`--max-transfers` limits the number of artifacts that are uploaded in parallel.
::::


# Configuration Files


```lakeHelp "translate-config"
Translate a Lake configuration file into a different language

USAGE:
  lake translate-config <lang> [<out-file>]

Translates the loaded package's configuration into another of
Lake's supported configuration languages (i.e., either `lean` or `toml`).
The produced file is written to `out-file` or, if not provided, the path of
the configuration file with the new language's extension. If the output file
already exists, Lake will error.

Translation is lossy. It does not preserve comments or formatting and
non-declarative configuration will be discarded.
```

:::lake «translate-config» "lang [«out-file»]"
Translates the loaded package's configuration into another of Lake's supported configuration languages (i.e., either `lean` or `toml`).
The produced file is written to `out-file` or, if not provided, the path of the configuration file with the new language's extension.
If the output file already exists, Lake will error.

Translation is lossy.
It does not preserve comments or formatting and non-declarative configuration is discarded.
:::
