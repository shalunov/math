import IU1077FoldDisplacement
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {δ : ℕ} (hh : W.FourPoint δ)
include hh

/-- A finite set of torsion elements of bounded size cannot all
take one remote torsion element to torsion by left multiplication. -/
theorem finite_fold {x : G} (S : Finset G) {m : ℕ}
    (bound : ∀ h ∈ S, W.d 1 h ≤ m)
    (far : 12*m + 24*δ ≤ W.d 1 x)
    (t : IsOfFinOrder x) (u : ∀ h ∈ S, IsOfFinOrder h ∧ IsOfFinOrder (h*x)) :
    S.card ≤ Nat.card (W.ball (16*δ)) := by
  obtain ⟨p,a,b⟩ := W.geodesic 1 x (3*m+8*δ) (W.d 1 x-(3*m+8*δ)) (by omega)
  have c : W.d 1 p + W.d p x = W.d 1 x := by omega
  have e (h : S) : W.d p (h.val*p) ≤ 16*δ := by
    have z := bound h.val h.property
    obtain ⟨f,v⟩ := u h.val h.property
    exact W.fold_displacement hh f c (by omega)
      (W.folded_middle hh t v c (by omega) (by omega))
  let f : S → W.ball (16*δ) := fun h => ⟨_,W.d_le.mp (e h)⟩
  have : Finite (W.ball (16*δ)) := (W.ball_finite _).to_subtype
  rw [← show Nat.card S = S.card by rw [Nat.card_eq_fintype_card,Fintype.card_coe]]
  exact Nat.card_le_card_of_injective f (fun a b h =>
    Subtype.ext (mul_right_cancel (mul_left_cancel (congrArg Subtype.val h))))

theorem infinite_member {H : Subgroup G} (inf : Infinite H) :
    ∃ g ∈ H, ¬ IsOfFinOrder g := by
  by_contra! h
  have hi : (H : Set G).Infinite := Set.infinite_coe_iff.mp inf
  obtain ⟨S,sub,e⟩ := hi.exists_subset_card_eq (Nat.card (W.ball (16*δ))+1)
  obtain ⟨m,_,b⟩ := W.finite_request S.finite_toSet 0
  obtain ⟨x,hx,hb⟩ := Set.not_subset.mp (show ¬ (H : Set G) ⊆ W.ball (12*m+24*δ)
    from fun le => hi ((W.ball_finite _).subset le))
  have far : 12*m + 24*δ ≤ W.d 1 x := le_of_not_ge fun t => hb
    (by simpa only [inv_one,one_mul] using W.d_le.mp t)
  have t := W.finite_fold hh S (m := m) (fun g hg => W.d_le.mpr (by rw [inv_one,one_mul]; exact b hg))
    far (h x hx) (fun g hg => ⟨h g (sub hg),h _ (mul_mem (sub hg) hx)⟩)
  omega

end
end IU1077.Alphabet
