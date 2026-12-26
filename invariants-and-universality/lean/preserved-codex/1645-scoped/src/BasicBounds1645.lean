import Problems1645

/-! List bounds for ordinal-indexed covering problems in the Boolean extension. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645.Problem
open Cardinal
universe u
variable {B : Type u} [CompleteBooleanAlgebra B]

/-- Enumerate admissible condition-guest pairs, assigning one global host
    to each pair. The embedding works on the original condition. -/
theorem coverOfCount (P : Problem B) {μ : Cardinal.{u}} (hs : #(B × P.Guest) ≤ μ)
    (hG : ∃ G, P.guest ⊤ G) (he : ∀ q G, P.guest q G → ∃ H, P.host ⊤ H ∧ P.fits q G H) :
    P.Cover μ.ord ⊤ := by
  let S := {z : B × P.Guest // P.guest z.1 z.2}
  obtain ⟨G₀,h₀⟩ := hG
  let _ : Nonempty S := ⟨⟨(⊤,G₀),h₀⟩⟩
  have hsize : #S ≤ #(μ.ord.ToType) :=
    (Cardinal.mk_subtype_le _).trans (hs.trans_eq (mk_ord_toType μ).symm)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hsize
  let d := Function.invFun e
  have hd : Function.LeftInverse d e := Function.leftInverse_invFun e.injective
  let H (z : S) := (he z.val.1 z.val.2 z.property).choose
  refine ⟨fun i => H (d i), fun i => (he _ _ (d i).property).choose_spec.1, ?_⟩
  intro q hq _ G hg
  let z : S := ⟨(q,G),hg⟩
  refine ⟨q,hq,le_rfl,e z,?_⟩
  change P.fits q G (H (d (e z)))
  rw [hd z]
  exact (he q G hg).choose_spec.2

/-- A single admissible guest rules out an empty list on each positive condition. -/
theorem shorterOne (P : Problem B) (hG : ∀ p, ∃ G, P.guest p G)
    (τ : Ordinal.{u}) (hτ : τ < (1 : Cardinal.{u}).ord) (p : B) (hp : ⊥ < p) :
    ¬ P.Cover τ p := by
  rintro ⟨_,_,h⟩
  obtain ⟨G,hg⟩ := hG p
  obtain ⟨_,_,_,i,_⟩ := h p hp le_rfl G hg
  have hsize : 1 ≤ #(τ.ToType) := Cardinal.one_le_iff_ne_zero.mpr
    (Cardinal.mk_ne_zero_iff.mpr ⟨i⟩)
  exact (lt_ord.mp hτ).not_ge (hsize.trans_eq (mk_toType τ))

/-- A list valid globally remains a cover on every Boolean condition
    when the host laws restrict to subconditions. -/
theorem exactOfTop (P : Problem B) {μ : Cardinal.{u}}
    (hm : ∀ p H, P.host ⊤ H → P.host p H) (hi : P.Cover μ.ord ⊤)
    (lo : ∀ τ : Ordinal.{u}, τ < μ.ord → ∀ p : B, ⊥ < p → ¬ P.Cover τ p) :
    P.Exact μ := by
  obtain ⟨L,hl,hc⟩ := hi
  exact ofBounds (fun p => ⟨L, fun j => hm p _ (hl j),
    fun q hq _ G hg => hc q hq le_top G hg⟩) lo

end IU1645.Problem
end

#print axioms IU1645.Problem.coverOfCount
#print axioms IU1645.Problem.shorterOne
#print axioms IU1645.Problem.exactOfTop
