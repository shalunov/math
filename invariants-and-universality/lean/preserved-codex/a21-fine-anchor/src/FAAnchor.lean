import FAPhysical

/-! Actual depth-one names, arbitrary cube coordinates. The application
at depth two uses exactly the seed of the old row as its label. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne
open Rule Spacer

theorem apart_of_seed_ne (e : Tolerances) (w v : Word Bits 1) (j k : Row e 1)
    (hne : seed e w j ≠ seed e v k) :
    Replacement.Apart (angle e 1).q 16 (1/2)
      (name e true 1 w j) (name e true 1 v k) := by
  intro o T p U h h' hT hU
  have hlen := crop_exact h
  have hlen' := crop_exact h'
  obtain ⟨M⟩ := attained (crop (name e true 1 w j) o T) (crop (name e true 1 v k) p U)
  have hm := Fine.match_quarter e w v j k hne
    (h.trans_eq (actual_length e w j)) (h'.trans_eq (actual_length e v k)) hT hU M
  have hpos : 0 < T + U :=
    (Nat.pos_of_mul_pos_right ((angle e 1).pos.trans_le hT)).trans_le (Nat.le_add_right _ _)
  rw [fbar_eq (by rw [hlen,hlen']; exact hpos),hlen,hlen']
  exact Fine.half_distance hpos hm

/-- The old-span premise for the projected lists of seed labels.
No separation of the projected lists themselves is asserted. -/
theorem oldApart_seed (e : Tolerances) (w v : Word Bits 2) (j k : Row e 2) :
    Replacement.OldApart e 1 (fun u i => seed e u i) w v j k 16 (1/8) := by
  intro i i' hne o T p U h h' hT hU
  exact (by norm_num : (1/8 : ℝ) ≤ 1/2).trans
    (apart_of_seed_ne e (prev w) (prev v) (old e 1 w j i) (old e 1 v k i')
      hne o T p U h h' hT hU)

end ToralAbC.Symbolic.DepthOne
