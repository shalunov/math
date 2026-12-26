import IU1077LetterWeight
set_option autoImplicit false
namespace IU1077.Graded.Parameters
open Presentation Graded Subgroup
variable (P : Parameters)

theorem wt_dc {i : Fin 2} {A : Word} {u v : F₂} (ha : proj i (spell A) = 1)
    (h : DC (value (P.q 0) A) (P.q 0 u) (P.q 0 v)) :
    (proj i u).toAdd = (proj i v).toAdd := by
  obtain ⟨m,n,hm⟩ := h
  have he : spell A^m * u * spell A^n = v := P.initial_inj (by
    rw [map_mul,map_mul,map_zpow,map_zpow]; exact hm)
  rw [← he,map_mul (proj i),map_mul (proj i),map_zpow (proj i),map_zpow (proj i),ha,one_zpow,one_zpow,one_mul,mul_one]

theorem wt_zpow {i : Fin 2} {A : Word} {u : F₂} (ha : proj i (spell A) = 1)
    (h : P.q 0 u ∈ zpowers (value (P.q 0) A)) :
    (proj i u).toAdd = 0 := by
  obtain ⟨m,hm⟩ := mem_zpowers_iff.mp h
  have he : spell A^m = u := P.initial_inj (by rw [map_zpow]; exact hm)
  rw [← he,map_zpow,ha,one_zpow,toAdd_one]

/-- The words consisting solely of negative copies of the other letter
really are selected by the double-coset minimization, regardless of
the tie breaker used on other words. -/
theorem negs_transversal {i : Fin 2} {A : Word} (ha : proj i (spell A) = 1)
    {m r : ℕ} (hm : 0 < m) (hr : m ≤ r) :
    negs i m ∈ transversal (P.q 0) (value (P.q 0) A) r := by
  have hl : (negs i m).length = m := List.length_replicate
  have hn : value (P.q 0) (negs i m) ∉ zpowers (value (P.q 0) A) := by
    intro he
    have hw : wt i (negs i m) = 0 := P.wt_zpow ha he
    rw [wt_negs] at hw
    omega
  obtain ⟨T,ht,he⟩ := transverse _ (negs i m) (hl.le.trans hr) hn
  have hw : wt i (negs i m) = wt i T := P.wt_dc ha he
  rw [wt_negs] at hw
  have hle := ht.1.2.2 (negs i m) ((dc_equiv _).symm he)
  obtain ⟨hb,hu⟩ := wt_bound i T
  have hl' : T.length = m := by omega
  have heq := hu (by omega)
  rw [hl'] at heq
  rwa [← heq]

theorem negs_allowed {i : Fin 2} {A : Word} (ha : proj i (spell A) = 1)
    {m : ℕ} (hm : 0 < m) (hr : m ≤ P.d * A.length) :
    P.allowed (P.catalog 0) A i (negs i m) := by
  have ho : (proj i (FreeGroup.of i)).toAdd = 1 := by rw [proj_of,ite_eq_left rfl]; rfl
  refine ⟨P.negs_transversal ha hm hr,?_,?_,?_⟩
  · intro h
    have := P.wt_zpow ha h
    omega
  · by_cases h : i = 0
    · exact Or.inl h
    right
    intro e
    have he := P.wt_dc ha e
    rw [ho,x,proj_of,ite_eq_right (Ne.symm h),toAdd_one] at he
    omega
  intro h
  have he : (proj i (FreeGroup.of i)).toAdd = wt i (negs i m) := P.wt_dc ha h
  rw [ho,wt_negs] at he
  omega

end IU1077.Graded.Parameters
