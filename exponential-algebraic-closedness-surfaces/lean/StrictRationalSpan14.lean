module
public import StrictCharacterBasis14
@[expose] public section
noncomputable section
open Set Module
namespace EAC.ResultI.StrictCone
variable {r d n : ℕ}

theorem proper_annihilator_quotient {V W : Set (Point n)} {R} {X : Set (Vec n)}
    (h : FiberModel V R W) (test : FiberTest W X) (C : Rows r n) (ind : Indep C)
    (lt : r < n) (ann : Annihilates X C) : Dominant W (fun p => monMap C p.2) := by
  by_cases zero : r = 0
  · subst r
    intro f _ eq y
    obtain ⟨p,hp⟩ := h.irred.1
    rw [Subsingleton.elim y (monMap C p.2)]
    exact eq p hp
  rcases test r (by omega) lt C ind with ⟨pos,_⟩|hd
  · exact (const_not_one (c := 0) ann pos).elim
  · exact dominant_full_tuple hd

/-- Every integral transverse quotient can be completed to the top
dimension while preserving containment of its kernel. -/
theorem goodCone_quotient_inside_span {V W : Set (Point (d+2))} {R} {X : Set (Vec (d+2))}
    (h : FiberModel V R W) (hx : InitialComponent V X) (C : Rows r (d+2))
    (dom : Dominant W (fun p => monMap C p.2)) (sub : (integralRows C).ker ≤ Submodule.span ℂ X) :
    GoodDirection W X := by
  obtain ⟨D,hD,inc⟩ := extend_character_basis h.closed h.irred
    (d := d) (by simpa using h.codim.1) (by simpa using h.codim.2) C dom
  apply goodCone_character h hx D hD
  intro z hz
  apply sub
  change integralRows C z = 0
  rw [integralRows_apply]
  funext j
  obtain ⟨i,hh⟩ := inc j
  have he : addMap D z = 0 := (integralRows_apply D z).symm.trans hz
  change lin (C j) z = 0
  rw [← hh]
  exact congrFun he i

/-- All ambient ranks and all span dimensions: if the linear span of X is
defined over the rationals, the paper's exact FiberTest by itself implies
GoodDirection. The span need not be a plane or the whole ambient space. -/
theorem goodCone_rational_span {V W : Set (Point n)} {R} {X : Set (Vec n)}
    (h : FiberModel V R W) (hx : InitialComponent V X) (test : FiberTest W X)
    (C : Rows r n) (ind : Indep C) (eq : (integralRows C).ker = Submodule.span ℂ X) :
    GoodDirection W X := by
  have on : Function.Surjective (integralRows C) := fun v => by
    obtain ⟨x,he⟩ := ind v
    exact ⟨x,(integralRows_apply C x).trans he⟩
  have dim := (integralRows C).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr on,eq] at dim
  simp at dim
  have lower := finrank_span_lower hx.2.2.2.1
  have lt : r < n := by omega
  have ann : Annihilates X C := fun x hX => (integralRows_apply C x).symm.trans
    (show x ∈ (integralRows C).ker from eq.ge (Submodule.subset_span hX))
  have dom := proper_annihilator_quotient h test C ind lt ann
  obtain ⟨d,rfl⟩ : ∃ d, n=d+2 := ⟨n-2,by omega⟩
  exact goodCone_quotient_inside_span h hx C dom eq.le

end EAC.ResultI.StrictCone
end
