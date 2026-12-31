# Frame independence for `shtukas_definition`: what was built and how

Question 3 of issue #235 left one qualification: `ShtukaTheory.GalRep.frame` (`Challenge.lean` line 28265) picks one frame out of many with `Classical.epsilon`, so `Results.shtukas_definition` speaks about the frame that was chosen. The two files here prove that the choice does not matter, at every place where it reaches the statement.

## What is proved

| Theorem | File | Statement |
|---|---|---|
| `ShtukaTheory.Shtuka.FrameAudit.isPositive_iff_all_frames` | `FrameAudit.lean` | `m.IsPositive W ↔ IsPositiveAllFrames m W`: the positivity statement with the chosen frame is equivalent to the same statement for every frame family. This is the use of the frame in `Motive.Fixed.vec` (line 28621). Assumptions: `Chebotarev`, `HeightAverageLaws`, `StateTheory`, `ElementFunctorNoiseTheory`, `Nakayama`, `HasCross W`, `HasShort W`. |
| `ShtukaTheory.Shtuka.FrameAudit.lang_iff_all_frames` | `FrameAudit.lean` | `LangTheoremOverIntegers W ↔ LangAllFrames W`: the four uses of the frame in `LangTheoremOverIntegers` (lines 28706, 28709 twice, 28710). Same assumptions plus `W.HasShtukas`. The route and the name follow itzikgolo's comment on issue #235. |
| `AbelianMotives.shtukas_all_frames` | `FrameAuditHeadline.lean` | `ShtukasAllFrames`: the whole of `AbelianMotives.Shtukas` (line 37222) with an arbitrary frame family at all five places, with no assumption left. The proof is the repository's own proof of `AbelianMotives.shtukas` followed by the two equivalences. |

`ZAt_frame` (`ZAt W V (fun i => (V i).frame) s = Z W V s`) holds by `rfl`, so `ZAt` is exactly `Shtuka.Z` with the frame made a parameter.

## Result

Both files compile with no error and no warning from either file. `#print axioms` for each theorem:

```
'ShtukaTheory.Shtuka.FrameAudit.ZAt_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShtukaTheory.Shtuka.FrameAudit.isPositive_iff_all_frames' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShtukaTheory.Shtuka.FrameAudit.lang_iff_all_frames' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbelianMotives.shtukas_all_frames' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Neither file contains `sorry`, `admit`, `axiom`, `native_decide`, `unsafe` or `implemented_by`.

## Checks

1. **Build.** `lake build +FrameAudit` and `lake build +FrameAuditHeadline` end with no error (`build.log`).
2. **Axioms.** As above.
3. **Same statements.** `LangAllFrames`, `FixedAt` and `ShtukasAllFrames` were compared by script with `Challenge.lean` lines 28702 to 28711, 28615 to 28623 and 37222 to 37223. After whitespace normalisation they are identical apart from the frame family `A`, the hypothesis `Frames V A`, `ZAt ... A` in place of `Z`, and the new names.
4. **No other use of the frame.** On the compiled terms: starting from `AbelianMotives.Shtukas` and following every definition, structure constructor and theorem statement (11,067 constants), the chosen frame enters only through `Shtuka.Z` → `GalRep.shtuka` → `GalRep.tensor` → `GalRep.frame`. `Shtuka.Z` occurs exactly 5 times: 4 in `LangTheoremOverIntegers` and 1 in `Motive.Fixed.mk`. With `Shtuka.Z` blocked, `GalRep.frame` is not reachable from `AbelianMotives.Shtukas` at all. The same holds for the full statement of `Results.shtukas_definition` (line 37755, including its `κ_spec` and `NeBot` clauses; 11,081 constants): the same five uses, and no other route to the frame.
5. **Replay.** `leanchecker FrameAudit` and `leanchecker FrameAuditHeadline` exit 0 with no complaint (not run with `--fresh`, so Mathlib and the gln modules were not replayed by it).
6. **Negative control.** With `FixedAt.vec` changed to use the empty set as the frame family, the proof of `fixedAt_iff` fails with a type mismatch and `isPositive_iff_all_frames` then depends on `sorryAx`.

## The one change to the proofs

The helper `frames_of_minimal` (not used by the three theorems) failed at line 50: the cast `this ▸` went in the wrong direction. It now reads `rw [this]` followed by `exact ⟨_, fr, rfl⟩`. No definition and no theorem statement was changed.

## How to rebuild

```bash
git clone https://github.com/constantterm/gln && cd gln && git checkout 9924a353b78b2920c20fdf585ae0e302d6206451
cp /path/to/FrameAudit.lean /path/to/FrameAuditHeadline.lean .
printf '\n[[lean_lib]]\nname = "FrameAudit"\nroots = ["FrameAudit", "FrameAuditHeadline"]\nleanOptions = [{name = "autoImplicit", value = false}]\n' >> lakefile.toml
lake exe cache get
lake build +FrameAudit
lake build +FrameAuditHeadline
```

The `+` selects the module; without it `FrameAudit` names the whole library.

## Versions, sizes and times

- gln: commit `9924a353b78b2920c20fdf585ae0e302d6206451`. Lean: `leanprover/lean4:v4.34.1` (commit `5045d0056413266e57c625dcd7c365b10e377c52`). Mathlib: `d13f23b723b8a846827a245b89c10fc7d3f11612` from the Mathlib cache (8,908 files).
- Machine: 4 cores, 15 GB memory, Linux x86_64.
- Import closure, counted from the sources: `FrameAudit` needs 133 gln modules (22,273 lines with the file itself); `FrameAuditHeadline` needs 5,610 gln modules (736,313 lines with the file itself).
- Stage 1: 6 min 59 s for the dependencies, then 13 s for `FrameAudit` after the fix (31 Dec 2026, 08:02 to 08:09 UTC).
- Stage 2: from 08:10 to 11:59 UTC on 31 Dec 2026. The first run was stopped after 1,045 modules by a restart of the session running the build (no error); the second run reused them and built 4,337 more in 3 h 7 min.
- `sha256`: `FrameAudit.lean` `d4449905a9aa15a2fa3aa504ba86c4a3075cf22e54f45ca1b69a224c27e90d1d`, `FrameAuditHeadline.lean` `bbeca0b64580d81e01222b0b4aa83c531dab06314a9bc8ee3b55e1ec32f19e6c`.

## Credit

itzikgolo's comment on issue #235 gave the equivalence for `LangTheoremOverIntegers` and the route through `Equal`, `same_tensor`, `box_zero` and `Small.frames`. His `Recheck235.lean` was not attached to the comment, so `lang_iff_all_frames` here is written from the steps he describes and has not been compared with his file.

This work was AI-assisted.
