import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
MODULE = "github.com/frederik-jatzkowski/go-lean"
GOSETTA = "github.com/frederik-jatzkowski/gosetta"
IR_STAGES = ("frontend/loadedgo", "middle/filteredgo")
FILTERING_STAGE = "frontend/filtering"
STAGES = (*IR_STAGES, "frontend/supportcheck", FILTERING_STAGE, "frontend")
ENV = {**os.environ, "GOWORK": "off", "GOTOOLCHAIN": "go1.27.1"}


def go(root, *args):
    subprocess.run(["go", *args], cwd=root, env=ENV, check=True)


def generate(root):
    for spec in ("build/types.go", *(f"{stage}/spec.go" for stage in STAGES)):
        target = root / "internal/core" / spec
        content = target.read_text(encoding="utf-8")
        # Enable the spec only in the staging copy. The ignore tag also keeps
        # go mod tidy in the main module from pulling in the generator.
        tag = "//go:build ignore\n"
        if not content.startswith(tag):
            raise ValueError(f"{spec} must start with {tag.strip()}")
        target.write_text(content.replace(tag, "//go:build gosetta\n", 1), encoding="utf-8")

    pin = next(
        line.split()[-1]
        for line in Path(__file__).with_name("go.mod").read_text().splitlines()
        if line.startswith(f"require {GOSETTA} ")
    )
    go(root, "get", f"{GOSETTA}@{pin}")
    runner = root / "gosetta_generate.go"
    cli = root / "cmd/go-lean"
    bootstrap = cli.with_name("go-lean-bootstrap")
    cli.rename(bootstrap)
    cli.mkdir()
    (cli / "main.go").write_text(
        "package main\n"
        'import ("context"; "log"; "os"; "' + MODULE + '/internal/enums")\n'
        'func main() { if len(os.Args) != 3 || os.Args[1] != "generate" { log.Fatal("expected generate <path>") };'
        ' if err := enums.Process(context.Background(), ".", os.Args[2], true); err != nil { log.Fatal(err) } }\n',
        encoding="utf-8",
    )
    for stage in STAGES:
        if stage == FILTERING_STAGE:
            go(root, "run", "./cmd/go-lean", "generate", f"./internal/core/{stage}/model")
        if stage in IR_STAGES:
            # The IR spec defines its own sorts and can bootstrap without
            # compiling an older copy of those declarations.
            for name in ("ir_gen.go", "lean.gen.go"):
                (root / "internal/core" / stage / name).unlink(missing_ok=True)
        runner.write_text(
            "//go:build ignore\n\n"
            'package main\nimport ("log"; stage "' + MODULE + "/internal/core/" + stage + '")\n'
            "func main() { if err := stage.Spec().Generate(); err != nil { log.Fatal(err) } }\n",
            encoding="utf-8",
        )
        go(root, "run", "-tags=gosetta,gosettagen", runner.name)
        if stage == FILTERING_STAGE:
            go(root, "run", "./cmd/go-lean", "generate", f"./internal/core/{stage}/model")
    go(root, "run", "./cmd/go-lean", "generate", "./internal/core/frontend/supportedgo")
    (cli / "main.go").unlink()
    cli.rmdir()
    bootstrap.rename(cli)

    go(root, "run", "./cmd/go-lean", "transpile", "./internal/core/...")
    lake = root / "lakefile.toml"
    content = lake.read_text(encoding="utf-8")
    root_entry = "  'internal.core.frontend.supportcheck.pass_gen',\n"
    filtering_root = "  'internal.core.frontend.filtering.pass_gen',\n"
    frontend_root = "  'internal.core.frontend.pass_gen',\n"
    managed = "  'internal.core.frontend.supportedgo.checked_type_termination',\n"
    content = content.replace(root_entry, "").replace(filtering_root, "").replace(frontend_root, "").replace(managed, managed + root_entry + filtering_root + frontend_root)
    content = content.replace(
        "  # BEGIN gosetta managed roots\n  # END gosetta managed roots\n", ""
    )
    lake.write_text(content, encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description="Regenerate the Gosetta frontend")
    parser.add_argument("--check", action="store_true", help="Fail if generated sources differ")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="golean-gosetta-") as temporary:
        root = Path(temporary) / "go-lean"
        shutil.copytree(
            ROOT,
            root,
            ignore=shutil.ignore_patterns(".git", ".idea", ".lake", "site", ".gosetta-lock"),
        )
        generate(root)
        artifacts = [root / "lakefile.toml"]
        artifacts.extend(path for path in (root / "internal/core").rglob("*")
                         if path.is_file() and (path.suffix == ".lean"
                                                or path.name.endswith("_gen.go")
                                                or path.name == "lean.gen.go"))
        for artifact in artifacts:
            target = ROOT / artifact.relative_to(root)
            if args.check:
                if not target.is_file() or artifact.read_text(encoding="utf-8") != target.read_text(encoding="utf-8"):
                    raise SystemExit(f"Generated source differs: {target.relative_to(ROOT)}")
            else:
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(artifact, target)


if __name__ == "__main__":
    main()
