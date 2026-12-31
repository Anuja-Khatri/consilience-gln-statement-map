/-
The full shtuka part of `Results.shtukas_definition`, for every frame, with no hypothesis left:
`AbelianMotives.Shtukas` with an arbitrary frame family at all five places where the chosen frame is used.
The proof is the repository's own proof of `AbelianMotives.shtukas`, followed by the two equivalences in FrameAudit.lean.
-/
import Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.Shtukas
import FrameAudit

namespace AbelianMotives
open ShtukaTheory ShtukaTheory.Shtuka.FrameAudit

def ShtukasAllFrames : Prop := ∃ (_ : NoisesExist) (B : Base) (S : ModelOverPrimes.Sites B.zones.D) (W : HeightedPlaceSystem),
  Nonempty (W.In S) ∧ Scaling.TheoremC W ∧ Statement.RepresentationHasShtuka W ∧ LangAllFrames W ∧
    ∀ m : Positive.Motive, IsPositiveAllFrames m W

theorem shtukas_all_frames : ShtukasAllFrames := by
  obtain ⟨B⟩ := base_exists
  obtain ⟨S, W, I, -, _, c, -⟩ := B.exists_placeSystem_scaling_counts (P := fun _ => True) (.of_forall fun _ => trivial)
  exact ⟨inferInstance, B, S, W, ⟨I⟩, c, Shtuka.theoremD W, lang_iff_all_frames.1 (Lang.theoremE Count.countTheorem),
    fun m => (isPositive_iff_all_frames m).1
      (Positive.isPositive_of (Positive.periodsExist W Count.countTheorem) (Positive.Cover.covered B I m))⟩

end AbelianMotives

#print axioms AbelianMotives.shtukas_all_frames
