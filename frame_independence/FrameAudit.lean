/-
Frame independence for the shtuka layer of constantterm/gln
(commit 9924a353b78b2920c20fdf585ae0e302d6206451).

`GalRep.frame` picks one frame with `Classical.epsilon`. `Shtuka.Z` is the only definition through which that
choice reaches the statement `AbelianMotives.Shtukas`, at five places in Challenge.lean:
four in `LangTheoremOverIntegers` (lines 28706, 28709 twice, 28710) and one in `Positive.Motive.Fixed.vec` (line 28621).
This file replaces the chosen frame by an arbitrary one at all five and proves the statements equivalent.
-/
import Motives.AbelianVarieties.Shtukas.Shtuka.Existence
import Motives.AbelianVarieties.Shtukas.Shtuka.Vectors
import Motives.AbelianVarieties.Shtukas.Noise.IntegralMaps
import Motives.AbelianVarieties.Shtukas.LangTheorem.Defs
import Motives.AbelianVarieties.Shtukas.Statement.LangTheorem
import Motives.AbelianVarieties.Shtukas.Positivity.Statement

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ShtukaTheory.Shtuka.FrameAudit
open Filter Topology TensorProduct Module ShtukaTheory.Shtuka ShtukaTheory.Shtuka.Steps

/-! ### The construction with an arbitrary set of Galois elements in place of `V.frame` -/

section Defs
variable {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
  (W : HeightedPlaceSystem) (V : I → GalRep R O)

/-- `Shtuka.tensor` with `A i` in place of `(V i).frame`. -/
def tensorAt (A : I → Set GalQ) (s : I → ℝ) (Y : I → W.Boxes R M) : I → W.Boxes R (O ⊗[R] M) :=
  fun i n t => (V i).spread W (A i) (GalRep.win n) (s i) (Y i n t)

/-- `Shtuka.Z` with `A i` in place of `(V i).frame`. -/
def ZAt (A : I → Set GalQ) (s : I → ℝ) : I → W.Boxes R O :=
  fun i n t => W.move (resEquiv n (TensorProduct.rid R O)) (tensorAt W V A s (fun _ => W.β R) i n t)

/-- With the frame the repository chose, `ZAt` is `Z`, by definition. -/
theorem ZAt_frame (s : I → ℝ) : ZAt W V (fun i => (V i).frame) s = Z W V s := rfl

/-- Every selector that is a frame at the smallest exponent gives a family in `Frames`. -/
theorem frames_of_minimal {tr : O →ₗ[R] R} (hV : Small V tr) (g : I → Fin (finrank R O) → GalQ)
    (hg : ∀ᶠ i in I.𝒰, (V i).IsFrame (V i).expo (g i)) :
    Frames V fun i => ⋃ j, (V i).cls (V i).expo (g i j) := by
  obtain ⟨e, h⟩ := hV.frame
  obtain ⟨k, hk⟩ := I.exists_eq_const fun i => Fin.ofNat (e + 1) (V i).expo
  refine ⟨k, ?_⟩
  filter_upwards [h, hk, hg] with i ⟨_, f⟩ eq fr
  have : (k : ℕ) = (V i).expo := eq ▸ Nat.mod_eq_of_lt (Nat.lt_succ_of_le f.expo.1)
  rw [this]
  exact ⟨_, fr, rfl⟩

end Defs

/-! ### What `Equal` transports -/

section Transfer
variable [HeightAverageLaws] [StateTheory] {I : Index} {R M P Q : Type} [CommRing R] [Adic R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup P] [Module R P] [Module.Finite R P]
  [AddCommGroup Q] [Module R Q]
  {W : HeightedPlaceSystem} {φ : W.Fibre I} {Y Y' : I → W.Boxes R M} {a τ : ℝ}

theorem vec_iff (h : Equal φ Y Y') {x : I → M} : φ.Vec Y x a ↔ φ.Vec Y' x a :=
  ⟨fun b => Equal.congr (Equal.refl _) h b, fun b => Equal.congr (Equal.refl _) h.symm b⟩

theorem isLattice_congr (h : Equal φ Y Y') (l : φ.IsLattice Y) : φ.IsLattice Y' where
  box n t hn ht := (l.box n t hn ht).congr (h n t hn ht)
  smul m a k := Equal.congr h h (l.smul m a k)
  down n n' t hn h₁ h₂ := (l.down n n' t hn h₁ h₂).congr (h n t hn (h₂.trans h₁)) (h n' t (hn.mono h₁) h₂)

theorem closed_of_equal (h : Equal φ Y Y') {g : I → M →ₗ[R] Q} (c : φ.Closed Y g) : φ.Closed Y' g := by
  obtain ⟨P, i₁, i₂, i₃, i₄, Y₂, f, a, l, b, r⟩ := c
  exact ⟨P, i₁, i₂, i₃, i₄, Y₂, f, a, l, Equal.congr h (Equal.refl _) b, r⟩

theorem closed_iff (h : Equal φ Y Y') {g : I → M →ₗ[R] Q} : φ.Closed Y g ↔ φ.Closed Y' g :=
  ⟨closed_of_equal h, closed_of_equal h.symm⟩

variable [ElementFunctorNoiseTheory]

theorem N_le (h : Equal φ Y Y') (l : φ.IsLattice Y) {n t : I → ℕ} (hn : I.Modulus n) (ht : t ≤ n) :
    (φ.N fun i => Y i (n i) (t i)) ≤ φ.N fun i => Y' i (n i) (t i) :=
  ((l.box n t hn ht).toState.N_le_iff ((isLattice_congr h l).box n t hn ht).toState).2
    ((l.box n t hn ht).toState.self.congr (.refl _) (h n t hn ht))

theorem N_eq (h : Equal φ Y Y') (l : φ.IsLattice Y) {n t : I → ℕ} (hn : I.Modulus n) (ht : t ≤ n) :
    (φ.N fun i => Y i (n i) (t i)) = φ.N fun i => Y' i (n i) (t i) :=
  le_antisymm (N_le h l hn ht) (N_le h.symm (isLattice_congr h l) hn ht)

theorem partMod_eq (h : Equal φ Y Y') (l : φ.IsLattice Y) (g : I → M →ₗ[R] Q) {n t : I → ℕ}
    (hn : I.Modulus n) (ht : t ≤ n) : φ.partMod Y g n t = φ.partMod Y' g n t := by
  simp only [Fibre.partMod, N_eq h l hn ht]

theorem ball_eq (h : Equal φ Y Y') (l : φ.IsLattice Y) (τ : ℝ) : φ.ball Y τ = φ.ball Y' τ := by
  ext z
  simp only [Fibre.mem_ball]
  refine forall₂_congr fun n t => forall₃_congr fun hn ht _ => ?_
  rw [N_eq h l hn ht]

theorem spans_of_equal (h : Equal φ Y Y') (l : φ.IsLattice Y) {k : ℕ} {g : I → M →ₗ[R] Q} {x : Fin k → I → M}
    {σ : Fin k → ℝ} {T : ℝ} (sp : φ.Spans Y g x σ T) : φ.Spans Y' g x σ T where
  mem := sp.mem
  vec j := (vec_iff h).1 (sp.vec j)
  independent := sp.independent
  span le hy k := sp.span le ((ball_eq h l _).symm ▸ hy) k
  direct := sp.direct
  stable := by
    obtain ⟨n, hn, st⟩ := sp.stable
    exact ⟨n, hn, fun y hy => st y ((ball_eq h l _).symm ▸ hy)⟩

end Transfer

/-! ### `ZAt` and `Z` agree on every fibre, for every frame family and every positive scale -/

section Compare
variable [Chebotarev] [HeightAverageLaws] [StateTheory] [ElementFunctorNoiseTheory] [Nakayama]
  {W : HeightedPlaceSystem} [HasCross W] [HasShort W] {I : Index}
  {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M] {V : I → GalRep R O} {tr : O →ₗ[R] R} {A : I → Set GalQ} {s : I → ℝ}

theorem equal_tensorAt (hV : Small V tr) (hA : Frames V A) (hs : ∀ i, 0 < s i) {Y : I → W.Boxes R M}
    (hY : W.LowLattice Y s) : Equal (W.generic I) (tensorAt W V A s Y) (tensor W V s Y) := by
  have := hV.free; have := hV.finite; have := hV.nontrivial
  intro n t hn ht
  rcases hn.admissible_or with h | h
  · exact same_tensor hV hA h hs (std_self hs) hY hn ht
  · have z {B : I → Set GalQ} (hB : Frames V B) :=
      hV.same_average_zero (hB.stable.choose_spec.mono fun _ h => ⟨_, h⟩) (box_zero (hY.box n t hn ht) ht h)
        (fun i => GalRep.win (n i)) s
    exact (z hA).trans (z hV.frames).symm

theorem equal_ZAt (hV : Small V tr) (hA : Frames V A) (hs : ∀ i, 0 < s i) (φ : W.Fibre I) :
    Equal φ (ZAt W V A s) (Z W V s) := by
  have := hV.free; have := hV.finite
  exact Equal.fibre ((equal_tensorAt hV hA hs (lowLattice_β W R s)).transport (TensorProduct.rid R O)) φ

end Compare

/-! ### The fifth place: `Positive.Motive.IsPositive` -/

section Positive
open ShtukaTheory.Positive

/-- `Motive.Fixed` with an arbitrary frame family in the field `vec`. Every other field is copied unchanged. -/
structure FixedAt (m : Motive) (W : HeightedPlaceSystem) {I : Index} (A : I → Set GalQ) (v : Spot)
    (x : I → m.O) (q : I → ℤ) : Prop where
  prime : v.p.Prime
  notMem : v.p ∉ m.V.S
  degOne : v.frob ∈ m.V.G
  commute : ∀ᶠ i in I.𝒰, Commute (m.V.ρ v.frob) (x i)
  vec : ∀ᶠ ω in I.nearly fun _ => W.anchored m.V.G v,
    (W.fibre I ω 0).Vec (ZAt W (fun _ => m.V) A 1) (fun i => m.V.conj (W.mover v (ω i)) (x i)) 0
  negligible : I.Negligible fun i => q i
  norm (n : I → ℕ) : I.Modulus n → ∀ᶠ i in I.𝒰, m.tr (m.d (x i) * x i) - q i ∈ mults ℤ_[2] ℤ_[2] (n i)

/-- `Motive.IsPositive` for every frame family. -/
def IsPositiveAllFrames (m : Motive) (W : HeightedPlaceSystem) : Prop :=
  ∀ (I : Index) (A : I → Set GalQ), Frames (fun _ : I => m.V) A →
    ∀ (v : Spot) (x : I → m.O) (q : I → ℤ), FixedAt m W A v x q → ∀ᶠ i in I.𝒰, 0 ≤ q i

variable [Chebotarev] [HeightAverageLaws] [StateTheory] [ElementFunctorNoiseTheory] [Nakayama]
  {W : HeightedPlaceSystem} [HasCross W] [HasShort W]

theorem fixedAt_iff (m : Motive) {I : Index} {A : I → Set GalQ} (hA : Frames (fun _ : I => m.V) A) {v : Spot}
    {x : I → m.O} {q : I → ℤ} : FixedAt m W A v x q ↔ m.Fixed W v x q := by
  have := (m.small I).finite
  have e (ω : I → W.Place) : (W.fibre I ω 0).Vec (ZAt W (fun _ => m.V) A 1) (fun i => m.V.conj (W.mover v (ω i)) (x i)) 0 ↔
      (W.fibre I ω 0).Vec (Z W (fun _ => m.V) 1) (fun i => m.V.conj (W.mover v (ω i)) (x i)) 0 :=
    vec_iff (equal_ZAt (m.small I) hA (fun _ => one_pos) _)
  exact ⟨fun h => ⟨h.prime, h.notMem, h.degOne, h.commute, h.vec.mono fun ω => (e ω).1, h.negligible, h.norm⟩,
    fun h => ⟨h.prime, h.notMem, h.degOne, h.commute, h.vec.mono fun ω => (e ω).2, h.negligible, h.norm⟩⟩

theorem isPositive_iff_all_frames (m : Motive) : m.IsPositive W ↔ IsPositiveAllFrames m W :=
  ⟨fun h I _ hA v x q f => h I v x q ((fixedAt_iff m hA).1 f),
    fun h I v x q f => h I _ (m.small I).frames v x q ((fixedAt_iff m (m.small I).frames).2 f)⟩

end Positive

/-! ### The other four places: `LangTheoremOverIntegers` -/

section Lang

/-- `LangTheoremOverIntegers` with one arbitrary frame family `A` at all four uses of `Z`. -/
def LangAllFrames [NoisesExist] (W : HeightedPlaceSystem) : Prop :=
  ∀ (I : Index) (R O Q : Type) [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup Q] [Module R Q]
    [Module.Free R Q] [Module.Finite R Q] (V : I → GalRep R O) (tr) (g : I → O →ₗ[R] Q) (ω : I → W.Place)
    (A : I → Set GalQ), Frames V A →
    Shtuka.Small V tr → GoodPlace W V ω → (∀ᶠ i in I.𝒰, Function.Surjective (g i)) →
    (∀ᶠ i in I.𝒰, ∀ z, g i z = 0 → Commute ((V i).ρ (W.frob (ω i))) z) → (W.fibre I ω 0).Closed (ZAt W V A 1) g →
    (∀ T > 0, ∃ ν₀, ∀ n t ν, I.PowSize R n ν → ν₀ ≤ ν → t ≤ n → I.PowSize R t T →
      ∀ s : I → ℝ, (∀ i, 1 ≤ s i) → (∀ᶠ i in I.𝒰, s i ≤ W.char (ω i)) →
      (W.fibre I ω 0).partMod (ZAt W V A s) g n t = (W.fibre I ω 0).partMod (ZAt W V A 1) g n t) →
    ∃ (k : ℕ) (x : Fin k → I → O) (τ : Fin k → ℝ), ∀ T, (W.fibre I ω 0).Spans (ZAt W V A 1) g x τ T

variable [Chebotarev] [HeightAverageLaws] [StateTheory] [ElementFunctorNoiseTheory] [Nakayama]
  {W : HeightedPlaceSystem} [HasCross W] [HasShort W] [W.HasShtukas]

theorem lang_iff_all_frames : LangTheoremOverIntegers W ↔ LangAllFrames W := by
  constructor
  · intro H I R O Q _ _ _ _ _ _ _ _ V tr g ω A hA sm good onto comm cl per
    have := sm.free; have := sm.finite
    have zf := HeightedPlaceSystem.HasShtukas.zFacts (W := W) sm
    have e {s : I → ℝ} (hs : ∀ i, 0 < s i) : Equal (W.fibre I ω 0) (Z W V s) (ZAt W V A s) :=
      (equal_ZAt sm hA hs _).symm
    have l {s : I → ℝ} (hs : ∀ i, 0 < s i) : (W.fibre I ω 0).IsLattice (Z W V s) := zf.lattice 0 hs good
    have one : ∀ i : I, (0 : ℝ) < (1 : I → ℝ) i := fun _ => one_pos
    obtain ⟨k, x, τ, sp⟩ := H I R O Q V tr g ω sm good onto comm ((closed_iff (e one)).2 cl) fun T hT => by
      obtain ⟨ν₀, h⟩ := per T hT
      refine ⟨ν₀, fun n t ν hn big le ht s hs hs' => ?_⟩
      have pos : ∀ i, 0 < s i := fun i => one_pos.trans_le (hs i)
      rw [partMod_eq (e pos) (l pos) g hn.modulus le, partMod_eq (e one) (l one) g hn.modulus le]
      exact h n t ν hn big le ht s hs hs'
    exact ⟨k, x, τ, fun T => spans_of_equal (e one) (l one) (sp T)⟩
  · intro H I R O Q _ _ _ _ _ _ _ _ V tr g ω sm good onto comm cl per
    exact H I R O Q V tr g ω _ sm.frames sm good onto comm cl per

end Lang

end ShtukaTheory.Shtuka.FrameAudit

#print axioms ShtukaTheory.Shtuka.FrameAudit.ZAt_frame
#print axioms ShtukaTheory.Shtuka.FrameAudit.isPositive_iff_all_frames
#print axioms ShtukaTheory.Shtuka.FrameAudit.lang_iff_all_frames
