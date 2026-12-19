"""Run with lake env in BernoulliFrames after lake build."""

import os
from pathlib import Path
import re
import subprocess
import tempfile


# Each alternative must first elaborate as a proposition without the proof project.
CHANGES = {
    "exact_negation": [
        ("¬ (∀", "(∀"),
        ("0 < r →", "0 ≤ r →"),
        ("r ≤ 1/2", "r < 1/2"),
        ("0 < d →", "0 ≤ d →"),
        ("dirac false", "dirac true"),
        ("(2 : ℝ≥0∞)⁻¹ • dirac true", "(3 : ℝ≥0∞)⁻¹ • dirac true"),
        ("if ω i then 1 else -1", "if ω i then 1 else 0"),
        ("r^(i+1)", "r^i"),
        ("r^(i+1) / 2", "r^(i+1)"),
        ("Lp ℂ 2 μ", "Lp ℂ 1 μ"),
        ("conj (Complex.exp", "id (Complex.exp"),
        ("2 * Real.pi", "Real.pi"),
        ("Λ.Countable ∧ ", ""),
        ("0 < A ∧", "0 ≤ A ∧"),
        ("A ≤ B", "A < B"),
        ("∀ f : Lp", "∃ f : Lp"),
        ("Summable (fun t : Λ => ‖F f t‖ ^ 2) ∧", ""),
        ("A * ‖f‖ ^ 2 ≤", "A * ‖f‖ ^ 2 ≥"),
        ("≤ B * ‖f‖ ^ 2", "≥ B * ‖f‖ ^ 2"),
        ("‖F f t‖ ^ 2", "‖F f t‖ ^ 1"),
        ("↔", "→"),
        ("0 < k ∧ ", ""),
        ("2 * (k:ℝ)", "(k:ℝ)"),
    ],
    "generic_frames": [
        ("IsGδ G ∧ ", ""),
        ("Ioo 0 (1/3)", "Ioo 0 (1/2)"),
        ("Ioo 0 (1/3) ⊆ closure G", "G ⊆ closure G"),
        ("volume (Ioo 0 (1/3) \\ G)", "volume G"),
        ("∀ r ∈ G", "∃ r ∈ G"),
        ("Transcendental ℤ r", "IsAlgebraic ℤ r"),
        ("∃ S : Set ℤ, ∀ d : ℝ, 0 < d →", "∀ d : ℝ, 0 < d → ∃ S : Set ℤ,"),
        ("(k:ℝ)/d", "(k:ℝ)*d"),
        ("¬ ∃ a b c", "∃ a b c"),
        ("∃ a b c : ℝ", "∃ a b c : ℤ"),
        ("conj (e c x) * e a x", "conj (e c x) * e b x"),
    ],
}


def main():
    source = Path("Interface.lean").read_text(encoding="utf-8")
    types = re.findall(r"^theorem (\w+) : (.*?) :=\n  (BernoulliFrames\.\w+)$", source, re.M | re.S)
    if [name for name, _, _ in types] != list(CHANGES):
        raise SystemExit("Check the interface format and names")
    imports = re.findall(r"^(?:public import Mathlib\..+|open .+)$", source, re.M)
    expected = ["module", *imports]
    bridge = ["module", "import Expected", "import BernoulliFrames"]
    controls = bridge.copy()
    first = len(controls) + 1
    for name, statement, proof in types:
        expected.append(f"@[expose] public def Claim_{name} : Prop := {statement}")
        bridge.append(f"theorem check_{name} : Claim_{name} := {proof}")
        for old, new in CHANGES[name]:
            changed = statement.replace(old, new)
            if changed == statement:
                raise SystemExit(f"No match in {name}: {old}")
            key = f"Variant{len(controls)}"
            expected.append(f"@[expose] public def {key} : Prop := {changed}")
            controls.append(f"example : {key} := {proof}")

    paths = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep)]
    deps = paths[: 1 + paths.index(Path(".lake/packages/mathlib/.lake/build/lib/lean").resolve())]
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)

        def compile_module(name, lines, search, *, success=True):
            (work / f"{name}.lean").write_text("\n".join(lines) + "\n", encoding="utf-8")
            env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, *search])))
            result = subprocess.run(
                ["lean", "-DautoImplicit=false", "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean"],
                cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            )
            if result.returncode != (0 if success else 1):
                raise SystemExit(f"Unexpected exit for {name}: {result.returncode}\n{result.stdout}")
            return result.stdout

        missing = compile_module("Probe", ["module", "import BernoulliFrames"], deps, success=False)
        if "unknown module prefix 'BernoulliFrames'" not in missing:
            raise SystemExit(missing)
        compile_module("Expected", expected, deps)
        print("Both statements and all variants elaborated on the Mathlib-only path")
        compile_module("Bridge", bridge, paths)
        print("The two project proofs fit the independently elaborated statements directly")
        output = compile_module("Controls", controls, paths, success=False)
        errors = re.findall(r"^Controls\.lean:(\d+):\d+: error[^:]*: Type mismatch", output, re.M)
        if [int(n) for n in errors] != list(range(first, len(controls) + 1)) or output.count(": error") != len(errors):
            raise SystemExit(output)
        print(f"All {len(errors)} modified signatures rejected by type mismatch")


if __name__ == "__main__":
    main()
