# Five questions for the author and for experts

Each is an open question for the author and for experts. Each points at lines of `Challenge.lean` at commit `9924a353b78b`.

1. **Hasse-Weil, projective or proper.** `Results.hasse_weil_smooth_proper`: the automorphic clause `MainClauses.ArithmeticGeometry.Field.HasseWeilSerre` (line 24290) ranges over `ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety` (line 9620), which asks for a closed immersion into projective space. The smooth proper case enters through `MainClauses.ArithmeticGeometry.Proper.GoodReduction` (line 26765), with Betti numbers and an L-function outside bad places. Is the automorphy part meant to cover smooth proper varieties that are not projective? (The IsVariety and IsSmoothProper distinction was first noted in issue #179 and by mathadoor-labs.)
2. **Where existence lives.** `LocalCorrespondence.IsLocalLanglandsData` guards 15 clauses in 12 headlines. Existence of such data is asserted only in `LocalCorrespondence.LLC` (line 8289), a clause of `Results.words`. The other 11 guarded headlines are non-vacuous only together with `Results.words`. (Non-vacuity through LLC: issue #179, mathadoor-labs; a bridge lemma in issue #4.)
3. **Choice with a fallback.** 52 statement-layer definitions are values of `Classical.epsilon` (`epsilon_values.csv`). Each is pinned only where its predicate has a witness at the use. Issue #137 showed `toGL` has none for a non-invertible matrix. For which of the other 51 is a witness guaranteed?
4. **A replaced Mathlib structure.** `SymplecticTransfer.glMeas` (line 78) is a global, high-priority instance `MeasurableSpace (GL ι A) := borel _`. Mathlib's default for units is the comap along `Units.val`. Is the Borel structure intended for every `GL ι A`, including over the adeles, where the units topology is not the subspace topology?
5. **An arbitrary completion.** `Cover.Compl` (line 29052) and `Cover.Compl.of` (line 29060) take an arbitrary element of `Nonempty (Completes v)`. Do the statements that use them depend only on what the fields of `Completes` fix?

This work was AI-assisted and checked by Anuja Khatri.
