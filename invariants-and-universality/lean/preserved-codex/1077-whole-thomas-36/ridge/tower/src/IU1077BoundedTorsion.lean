import IU1077NewNormalizer
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {w : G} {C δ : ℕ}
    (hh : W.FourPoint δ) (line : W.LinearAxis w C)

include hh
theorem short_torsion {x : G} (fx : IsOfFinOrder x) :
    ∃ z : G, IsConj z x ∧ IsOfFinOrder z ∧ W.d 1 z ≤ 12*δ+4 := by
  obtain ⟨z,e,m⟩ := W.least_conjugate (MonoidHom.id G) (fun g => ⟨g,rfl⟩) x
  change IsConj z x at e
  obtain ⟨n,hn,l⟩ := isOfFinOrder_iff_pow_eq_one.mp fx
  have t := order_transfer e n l
  refine ⟨z,e,isOfFinOrder_iff_pow_eq_one.mpr ⟨_,hn,t⟩,?_⟩
  by_contra! big
  have best (u) : W.d 1 z ≤ W.d u (z*u) := by simpa only [one_mul] using m u 1 (one_mem _)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := W.power_increment hh big.le best i
  rw [t,W.d_zero.mpr rfl] at h
  omega

theorem bounded_torsion :
    ∃ B : ℕ, ∀ x : G, IsOfFinOrder x →
      ∃ z : G, IsConj z x ∧ IsOfFinOrder z ∧ ∀ y ∈ zpowers z, W.d 1 y ≤ B := by
  let A := {x ∈ W.ball (12*δ+4) | IsOfFinOrder x}
  have fin : A.Finite := (W.ball_finite _).subset (fun _ k => k.1)
  have f : (⋃ x ∈ A, (zpowers x : Set G)).Finite :=
    fin.biUnion (fun _ k => Set.finite_coe_iff.mp k.2.finite_zpowers)
  obtain ⟨B,_,b⟩ := W.finite_request f 0
  refine ⟨B,?_⟩
  intro x fx
  obtain ⟨z,t,ft,m⟩ := W.short_torsion hh fx
  have hz : z ∈ A := ⟨by simpa only [inv_one,one_mul] using W.d_le.mp m,ft⟩
  refine ⟨z,t,ft,?_⟩
  intro y hy
  rw [W.d_le,inv_one,one_mul]
  exact b (mem_iUnion₂.mpr ⟨z,hz,hy⟩)

end
end IU1077.Alphabet
