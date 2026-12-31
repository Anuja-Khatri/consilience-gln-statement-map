# Statement map of the 29 headline theorems of constantterm/gln

Commit `9924a353b78b2920c20fdf585ae0e302d6206451`. Challenge.lean sha256 `7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d` (the same file as at `2e2c0bfdd88e`, which the MIT checks use). Mathlib `d13f23b723b8`.

Counts are of declarations defined inside Challenge.lean (Mathlib and Lean core excluded). "Reached by name" follows every repo name a statement mentions, through definition bodies and structure fields. This is a reading of the text and misses some dot notation uses, so treat the counts as approximate. "Including dot notation" also follows `x.foo` uses that resolve to a repo type already reached. Instances found by type class search are not followed. The per headline lists are in `headline_dependencies.csv`.

| No. | alphaXiv title | Lean declaration | Line in Challenge.lean | Restates or includes | Repo definitions named directly | Repo declarations reached by name | Including dot notation uses | Clauses under IsLocalLanglandsData | Mathlib names in the statement |
|---|---|---|---|---|---|---|---|---|---|
| 1 | From Galois representations to automorphic forms | `Results.galois_to_automorphic` | 37661 |  | 6 | 634 | 764 | 1 |  |
| 2 | From automorphic forms to Galois representations | `Results.automorphic_to_galois` | 37672 |  | 15 | 794 | 914 | 1 |  |
| 3 | Ramanujan and Selberg | `Results.ramanujan_selberg` | 37630 |  | 8 | 404 | 512 | 1 |  |
| 4 | The Riemann hypothesis for standard and pair L-functions | `Results.riemann_hypothesis_standard_and_pairs` | 37634 |  | 14 | 326 | 484 | 1 | _root_.RiemannHypothesis |
| 5 | Cusp forms as covers | `Results.cusp_forms_are_covers` | 37627 |  | 4 | 598 | 824 | 0 |  |
| 6 | Cusp forms and irreducible representations | `Results.cusp_forms_equiv_irreducible_representations` | 37650 |  | 23 | 858 | 1233 | 0 |  |
| 7 | Functorial transfer | `Results.functoriality_all_representations` | 37658 |  | 12 | 1361 | 1619 | 0 |  |
| 8 | Base change, induction and the strong Artin conjecture | `Results.base_change_induction_strong_artin` | 37639 |  | 10 | 835 | 1033 | 2 |  |
| 9 | Recognizing Artin representations | `Results.artin_type_implies_artin` | 37684 |  | 7 | 571 | 682 | 1 |  |
| 10 | Maass forms at the spectral threshold | `Results.eigenvalue_one_quarter_implies_artin` | 37647 |  | 8 | 447 | 593 | 0 |  |
| 11 | Automorphic lifts and Sato-Tate distributions | `Results.riemann_hypothesis_automorphic_and_sato_tate` | 37664 |  | 19 | 683 | 932 | 2 |  |
| 12 | Purity and the Riemann hypothesis | `Results.purity_and_riemann_hypothesis` | 37643 |  | 8 | 546 | 699 | 1 |  |
| 13 | Hasse-Weil functions of smooth proper varieties | `Results.hasse_weil_smooth_proper` | 37692 |  | 13 | 878 | 1041 | 1 | AlgebraicGeometry.Scheme; AlgebraicGeometry.Spec; CategoryTheory.Limits.pullback.snd |
| 14 | Weight and monodromy | `Results.weight_monodromy_theorem` | 37681 |  | 5 | 544 | 612 | 0 |  |
| 15 | Arithmetic representations and the de Rham condition | `Results.arithmetic_representations_de_rham` | 37677 |  | 6 | 436 | 572 | 1 |  |
| 16 | Weights zero and one and abelian varieties | `Results.weights_zero_one_iff_abelian_varieties` | 37686 |  | 11 | 623 | 761 | 1 |  |
| 17 | Grothendieck's section conjecture | `Results.section_conjecture_theorem` | 37699 |  | 58 | 292 | 614 | 0 | AlgebraicGeometry.GeometricallyConnected; AlgebraicGeometry.IsProper; AlgebraicGeometry.SmoothOfRelativeDimension; AlgebraicGeometry.Spec; CategoryTheory.Over |
| 18 | The Grothendieck-Katz p-curvature conjecture | `Results.p_curvature_theorem` | 37725 |  | 12 | 24 | 41 | 0 |  |
| 19 | Compatibility of the underlying constructions | `Results.words` | 37621 |  | 22 | 1021 | 1187 | 2 |  |
| 20 | Points and zeros | `Results.points_are_zeros_definition` | 37753 |  | 4 | 107 | 297 | 0 |  |
| 21 | Shtukas and arithmetic bases | `Results.shtukas_definition` | 37755 | GaussianFoundations.Crossings.κ_spec | 3 | 257 | 645 | 0 |  |
| 22 | Period rings | `Results.periodRings` | 37757 |  | 2 | 203 | 204 | 0 |  |
| 23 | Arthur parameters for split groups | `Results.arthurForm` | 37770 | ArthurParameters.DualLieAlgebra.exists_dual | 5 | 11 | 39 | 0 | IsDedekindDomain.HeightOneSpectrum; NumberField.RingOfIntegers |
| 24 | Generic temperedness | `Results.genericTempered` | 37775 |  | 1 | 5 | 26 | 0 |  |
| 25 | Ramanujan | `Results.ramanujan` | 37730 | ramanujan_selberg | 1 | 405 | 513 | 0 |  |
| 26 | The Riemann hypothesis for motives | `Results.riemannForMotives` | 37732 | purity_and_riemann_hypothesis; galois_to_automorphic; hasse_weil_smooth_proper | 3 | 1110 | 1314 | 0 |  |
| 27 | Automorphy of motives | `Results.automorphyOfMotives` | 37734 | galois_to_automorphic; hasse_weil_smooth_proper | 2 | 1040 | 1206 | 0 |  |
| 28 | The grand Riemann hypothesis | `Results.grandRiemann` | 37736 | riemann_hypothesis_standard_and_pairs; riemann_hypothesis_automorphic_and_sato_tate | 2 | 753 | 1004 | 0 |  |
| 29 | The eigenvalue 1/4 and Artin type | `Results.eigenvalueOneQuarter` | 37738 | eigenvalue_one_quarter_implies_artin; artin_type_implies_artin | 2 | 772 | 916 | 0 |  |
