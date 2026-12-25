#!/usr/bin/env python3
"""Run actual Comparator and bind its result to the checked source hashes."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from time import monotonic
import tempfile

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("--lake", default="lake")
parser.add_argument("--no-sandbox", action="store_true")
parser.add_argument("--with-con-ron", action="store_true", help="Also check the export with the toolchain’s bundled con-ron")
args = parser.parse_args()
lake = Path(shutil.which(args.lake) or args.lake).resolve()
env = dict(os.environ)
env["PATH"] = str(lake.parent) + os.pathsep + env.get("PATH", "")

def source_manifest():
    files = sorted([*ROOT.glob("*.lean"), *(ROOT / "TP3").rglob("*.lean")])
    files += [ROOT / name for name in
              ("comparator-sharp.json", "lean-toolchain", "lakefile.toml", "lake-manifest.json")]
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}

before = source_manifest()
config_file = ROOT / "comparator-sharp.json"
command = [str(lake), "comparator", "--config", str(config_file)]
if args.no_sandbox:
    command.append("--inadvisably-no-sandbox")
logs = ROOT / "verification" / "sharp"
logs.mkdir(parents=True, exist_ok=True)
name = "comparator-con-ron" if args.with_con_ron else "comparator-main"
# Palomar supplies its own protected checker configuration. For a separate
# local second-kernel check, add the bundled con-ron to an ephemeral copy.
config = json.loads(config_file.read_text())
if args.with_con_ron:
    config.pop("enable_nanoda", None)
    config["external_kernels"] = {"nanoda": ["nanoda_bin"], "con-ron": ["con-ron"]}
start = monotonic()
with tempfile.TemporaryDirectory(prefix="tp3-comparator-") as temp:
    if args.with_con_ron:
        temporary_config = Path(temp) / "comparator.json"
        temporary_config.write_text(json.dumps(config))
        command[3] = str(temporary_config)
    with (logs / (name + ".log")).open("w") as output:
        result = subprocess.run(command, cwd=ROOT, env=env, stdout=output, stderr=subprocess.STDOUT)
elapsed_seconds = monotonic() - start
log = (logs / (name + ".log")).read_text()
after = source_manifest()
stable = before == after
lean = "Lean default kernel accepts the solution" in log
nanoda = "nanoda kernel accepts the solution" in log
con_ron = "con-ron kernel accepts the solution" in log
accepted = (result.returncode == 0 and stable and lean and nanoda
            and (not args.with_con_ron or con_ron) and "Your solution is okay!" in log)
report = {
    "checked_at_utc": datetime.now(timezone.utc).isoformat(),
    "command": ["lake", "comparator", "--config",
                "<temporary config>" if args.with_con_ron else config_file.name,
                *(["--inadvisably-no-sandbox"] if args.no_sandbox else [])],
    "exit_code": result.returncode,
    "elapsed_seconds": round(elapsed_seconds, 3),
    "checker_configuration": config,
    "source_stable": stable,
    "exact_comparison_passed": accepted,
    "lean_kernel_accepted": lean,
    "nanoda_accepted": nanoda,
    "con_ron_accepted": con_ron if args.with_con_ron else None,
    "sandbox_disabled": args.no_sandbox,
    "log_sha256": hashlib.sha256(log.encode()).hexdigest(),
    "source_sha256": after,
}
(logs / (name + "-status.json")).write_text(json.dumps(report, indent=2) + "\n")
print(f"Comparator and requested kernels: {'PASS' if accepted else 'FAIL'} ({elapsed_seconds:.2f}s)")
sys.exit(0 if accepted else 1)
