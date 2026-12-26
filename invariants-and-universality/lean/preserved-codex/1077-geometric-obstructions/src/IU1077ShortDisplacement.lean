import IU1077SubgroupGap
import IU1077PeriodCoordinates
set_option autoImplicit false
open scoped Classical Pointwise
namespace IU1077.Graded.Parameters
noncomputable section
open Presentation Graded Function Set Subgroup
variable (P : Parameters)

theorem conjugate_zpowers {a g z : P.GroupAtInfinity} (hz : z ∈ zpowers a)
    (hn : z ≠ 1) (h : g*z*g⁻¹ ∈ zpowers a) :
    g ∈ normalizer (zpowers a : Set P.GroupAtInfinity) := by
  have hne : g*z*g⁻¹ ≠ 1 := fun he => hn ((MulAut.conj g).injective
    (show (MulAut.conj g) z = (MulAut.conj g) 1 by rw [map_one]; exact he))
  obtain ⟨n,h₁⟩ := mem_zpowers_iff.mp hz
  obtain ⟨m,h₂⟩ := mem_zpowers_iff.mp h
  apply mem_normalizer_iff_map_conj_eq.mpr
  change (zpowers a).map (MulAut.conj g).toMonoidHom = _
  have hz' : zpowers z = zpowers a := by
    rw [← h₁] at hn ⊢
    exact P.power_recovers hn
  rw [← hz',MonoidHom.map_zpowers]
  change zpowers (g*z*g⁻¹) = _
  rw [hz',← h₂]
  exact P.power_recovers (by rwa [h₂])

variable [Infinite P.GroupAtInfinity]

theorem outside (a : P.GroupAtInfinity) :
    ∃ i : Fin 2, P.limitMap (FreeGroup.of i) ∉ zpowers a := by
  by_contra! h
  have hf := (P.finite_order a).finite_zpowers
  have he := P.both_letters (zpowers a) (h 0) (h 1)
  rw [he] at hf
  exact (Set.infinite_univ : (Set.univ : Set P.GroupAtInfinity).Infinite)
    (finite_coe_iff.mp hf)

/-- A short independent conjugator moves the entire punctured period
subgroup away from itself. Otherwise two finite cyclic subgroups would
multiply to the whole infinite group. -/
theorem short_displaces {k : ℕ} {A w : Word}
    (ha : A ∈ periods (P.q k) (k+1)) (hw : w.length ≤ P.d*A.length)
    (hg : value P.limitMap w ∉ zpowers (value P.limitMap A))
    {z : P.GroupAtInfinity} (hz : z ∈ zpowers (value P.limitMap A)) (hn : z ≠ 1) :
    value P.limitMap w*z*(value P.limitMap w)⁻¹ ∉ zpowers (value P.limitMap A) := by
  intro hc
  let g := value P.limitMap w
  let a := value P.limitMap A
  have hle : zpowers g ≤ normalizer (zpowers a : Set P.GroupAtInfinity) :=
    zpowers_le.mpr (P.conjugate_zpowers hz hn hc)
  have ht : zpowers a ⊔ zpowers g = ⊤ :=
    P.short_generates ha (mem_sup_left (mem_zpowers a)) hw (mem_sup_right (mem_zpowers g)) hg
  have hf : (↑(zpowers a) * ↑(zpowers g) : Set P.GroupAtInfinity).Finite :=
    (finite_coe_iff.mp (P.finite_order a).finite_zpowers).mul
      (finite_coe_iff.mp (P.finite_order g).finite_zpowers)
  rw [← coe_mul_of_right_le_normalizer_left _ _ hle,ht,coe_top] at hf
  exact infinite_univ hf

theorem one_step {k : ℕ} {A : Word} (hd : 3 ≤ P.d)
    (ha : A ∈ periods (P.q k) (k+1)) (hn : value P.limitMap A ≠ 1)
    (H : Subgroup P.GroupAtInfinity) (hh : value P.limitMap A ∈ H) (ht : H ≠ ⊤) :
    ∃ i : Fin 2, let g := P.limitMap (FreeGroup.of i)
                 g*value P.limitMap A*g⁻¹ ∉ H := by
  obtain ⟨i,hi⟩ := P.outside (value P.limitMap A)
  refine ⟨i,?_⟩
  let w : Word := [(i,true)] ++ A ++ [(i,false)]
  have hw : w.length ≤ P.d*A.length := by
    have hmul := Nat.mul_le_mul_right A.length hd
    have hlen := ha.1.1
    simp only [w,List.length_append,List.length_cons,List.length_nil]
    omega
  have hv : value P.limitMap w = P.limitMap (FreeGroup.of i) * value P.limitMap A *
      (P.limitMap (FreeGroup.of i))⁻¹ := by
    rw [value,spell_append,spell_append,map_mul,map_mul,← map_inv]
    rfl
  have hne : value P.limitMap w ∉ zpowers (value P.limitMap A) := by
    rw [hv]
    exact P.short_displaces (w := [(i,true)]) ha
      ((show [(i,true)].length ≤ w.length by simp [w]).trans hw)
      hi (mem_zpowers _) hn
  intro _ hc
  exact ht (P.short_generates ha hh hw (hv.symm ▸ hc) hne)

theorem simple (hd : 3 ≤ P.d) : IsSimpleGroup P.GroupAtInfinity := by
  constructor
  intro H hH
  by_cases hb : H = ⊥
  · exact Or.inl hb
  right
  by_contra ht
  obtain ⟨u,k,A,ha,hn,hh⟩ := P.normalize_subgroup H hb
  obtain ⟨i,hi⟩ := P.one_step hd ha hn _ hh (P.relocate_proper ht u)
  have he : P.relocate H u = H := mem_normalizer_iff_map_conj_eq.mp
    (by rw [normalizer_eq_top_iff.mpr hH]; trivial)
  rw [he] at hi hh
  exact hi (hH.conj_mem _ hh _)

end
end IU1077.Graded.Parameters
