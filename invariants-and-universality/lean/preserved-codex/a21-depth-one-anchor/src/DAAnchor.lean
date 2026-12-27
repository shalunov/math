import DAPhysical
import DANumeric

/-! Restricted depth-one separation of actual decorated names on the same
cube fiber. Neither the offsets nor the two crop lengths have to agree. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne
open Spacer Replacement Feldman Finset
open scoped Classical

open Rule
variable (e : Tolerances) (w v : Word Bits 1) (j k : Row e 1)

theorem actual_length : (name e true 1 w j).length = (angle e 1).q :=
  (name_length e true 1 w j).trans (real_length e 1)

theorem period_ge : 256 ≤ period e := by
  have hd : (shape 0).N ^ 2 ∣ period e := Expansion.span_pow _ _
  exact (show 256 ≤ (shape 0).N ^ 2 by decide).trans
    (Nat.le_of_dvd (Expansion.Bpos _ _ _) hd)

theorem crop_bound (cube : (decoded e j).1 = (decoded e k).1)
    (hne : seed e w j ≠ seed e v k) {o T p U : ℕ}
    (h : o + T ≤ (angle e 1).q) (h' : p + U ≤ (angle e 1).q) (ht : 0 < T + U) :
    lower (shape 0).N (period e) (scale e) (ell e 0) (T + U) ≤
      fbar (crop (name e true 1 w j) o T) (crop (name e true 1 v k) p U) := by
  have hT := crop_exact (h.trans_eq (actual_length e w j).symm)
  have hU := crop_exact (h'.trans_eq (actual_length e v k).symm)
  obtain ⟨M⟩ := attained (crop (name e true 1 w j) o T) (crop (name e true 1 v k) p U)
  rw [fbar_eq (by rw [hT,hU]; exact ht), hT, hU]
  exact normalize (by decide : 0 < (shape 0).N) (ell_pos e) ht
    (match_bound e cube hne h h' M)

/-- For any common cube coordinate, both anchor slots can actually be
realized, even when the histories coincide. -/
theorem realized_pair (x : Branch.Cube 0) :
    ∃ j k : Row e 1, (decoded e j).1 = x ∧ (decoded e k).1 = x ∧
      seed e w j ≠ seed e v k := by
  let f : Row e 1 ≃ Branch.Cube 0 × Fin 2 :=
    (finCongr ((height_next 0 e).trans (congrArg (height e 0 * ·) (two 0 e)))).trans
      (Saturation.code (s := (phase e 0).s) (realized 0 e))
  obtain ⟨a,ha⟩ := f.surjective (x,0)
  obtain ⟨b,hb⟩ := f.surjective (x,1)
  change decoded e a = (x,0) at ha
  change decoded e b = (x,1) at hb
  refine ⟨a,b,congrArg Prod.fst ha,congrArg Prod.fst hb,?_⟩
  unfold seed
  rw [ha,hb]
  intro he
  have hi := (Fintype.equivFin (Rows.Tags 0 (height e 0))).injective he
  have hj := (Saturation.code (s := (phase e 0).s) (realized 0 e)).symm.injective
    (congrArg Prod.snd hi)
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd hj)

/-- Long crops of actual stage-one names with a common cube and unequal anchors. -/
theorem apart (cube : (decoded e j).1 = (decoded e k).1)
    (hne : seed e w j ≠ seed e v k) :
    Replacement.Apart (angle e 1).q 16 (1/2)
      (name e true 1 w j) (name e true 1 v k) := by
  intro o T p U h h' hT hU
  have hd : 4 ≤ D e := Rows.blocks_ge 0 (angle e 0)
  have hg := guards hd (period_ge e) (scale_pos e)
    ((q_one e).symm.le.trans hT) ((q_one e).symm.le.trans hU)
  exact (numeric (by decide : 256 ≤ (shape 0).N) (ell_large e) hg.1 hg.2).trans
    (crop_bound e w v j k cube hne (h.trans_eq (actual_length e w j))
      (h'.trans_eq (actual_length e v k)) ((by decide : 0 < 128).trans_le hg.1))
end ToralAbC.Symbolic.DepthOne
