import RelativeOrder1639

/-! Adjoin a pure cyclic factor on a piece of maximum relative order.
The root correction uses the original pure subgroup on a refinement. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632
namespace IU1639.NamedGroup.Middle
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}

variable {D : Type u} [AddCommGroup D] {A : B → AddSubgroup D}
    {S T : Set (B × D)} {x y : D}
variable {d : ℕ}

/-- A root present in the chart already has a representative in the
old span after refining. -/
def Pure (A : B → AddSubgroup D) (S : Set (B × D)) : Prop :=
  ∀ r, ⊥ < r → ∀ y ∈ A r, ∀ z : ℤ, z • y ∈ span S r →
    ∃ s, ⊥ < s ∧ s ≤ r ∧ ∃ u ∈ span S s, z • y = z • u

theorem new_coefficient (M : AddSubgroup D) (hd : 0 < d)
    (hx : addOrderOf ((QuotientAddGroup.mk' M) x) = d)
    (hy : d • y ∈ M) (t k : ℤ) (h : t • y - k • x ∈ M) :
    ∃ z : ℤ, t • y - t • z • x ∈ M := by
  have hy' : (d : ℤ) • y ∈ M := by rw [natCast_zsmul]; exact hy
  let g := (t.gcd d : ℤ)
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left t d
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right t d
  have h₁ : b * t = (d : ℤ) * a := by
    exact (congrArg (b * ·) ha).trans ((show b * (g*a) = g*b*a by ac_rfl).trans
      (congrArg (· * a) hb.symm))
  have h₂ : (b*k) • x ∈ M := by
    have hh := M.zsmul_mem h b
    rw [smul_sub,← mul_smul,h₁,mul_comm (d : ℤ),mul_smul,← mul_smul b k] at hh
    simpa only [sub_sub_cancel] using M.sub_mem (M.zsmul_mem hy' a) hh
  have hv : (d : ℤ) ∣ b*k := by
    rw [← hx,addOrderOf_dvd_iff_zsmul_eq_zero,← map_zsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr h₂
  have hb' : b ≠ 0 := by
    intro he
    rw [he,mul_zero] at hb
    exact (Int.natCast_ne_zero.mpr hd.ne') hb
  have hm : g ∣ k := Int.dvd_of_mul_dvd_mul_left hb' (by
    rw [mul_comm b g]
    exact hb ▸ hv)
  obtain ⟨l,hl⟩ := hm
  have hbz : g = t * t.gcdA d + (d : ℤ) * t.gcdB d := Int.gcd_eq_gcd_ab _ _
  rw [hl,hbz,mul_smul,add_zsmul] at h
  refine ⟨t.gcdA d * l,?_⟩
  have ht : ((d : ℤ) * t.gcdB d) • l • x ∈ M := by
    have hd' := addOrderOf_dvd_iff_zsmul_eq_zero.mp (show
      (addOrderOf ((QuotientAddGroup.mk' M) x) : ℤ) ∣ (d : ℤ) by rw [hx])
    rw [← map_zsmul] at hd'
    have hm' : (d : ℤ) • x ∈ M := (QuotientAddGroup.eq_zero_iff _).mp hd'
    rw [← mul_smul,mul_assoc,mul_comm,mul_smul]
    exact M.zsmul_mem hm' _
  rw [← sub_sub, mul_smul t] at h
  rw [mul_smul (t.gcdA d)]
  simpa only [sub_add_cancel] using M.add_mem h ht

theorem pure_add (ha : Antitone A) (h : Pure A S) (hx : x ∈ A p) (hd : 0 < d)
    (hf : Fixed S p x d) (hw : ∀ r, ⊥ < r → r ≤ p → ∀ y ∈ A r,
      ∃ s, ⊥ < s ∧ s ≤ r ∧ d • y ∈ span S s) : Pure A (insert (p,x) S) := by
  intro r hr y hy z hz
  have inc : S ⊆ insert (p,x) S := Set.subset_insert _ _
  rcases added hz with he|⟨hrp,k,hk⟩
  · obtain ⟨s,hs,hsr,u,hu,e⟩ := h r hr y hy z he
    exact ⟨s,hs,hsr,u,move inc le_rfl hu,e⟩
  obtain ⟨s,hs,hsr,he⟩ := hw r hr hrp y hy
  obtain ⟨v,hv⟩ := new_coefficient (span S s) hd (hf s hs (hsr.trans hrp)) he z k
    (smaller hsr hk)
  rw [← smul_sub] at hv
  obtain ⟨b,hb,hbs,u,hu,hu'⟩ := h s hs _ ((A s).sub_mem (ha hsr hy)
    ((A s).zsmul_mem (ha (hsr.trans hrp) hx) v)) z hv
  refine ⟨b,hb,hbs.trans hsr,u+v • x,(span _ _).add_mem (move inc le_rfl hu)
    ((span _ _).zsmul_mem (basic (Set.mem_insert _ _) ((hbs.trans hsr).trans hrp)) v),?_⟩
  rw [smul_add,← hu',smul_sub,sub_add_cancel]

theorem pure_union {c : Set (Set (B × D))} (hc : IsChain (· ⊆ ·) c) (hn : c.Nonempty)
    (h : ∀ T ∈ c, Pure A T) : Pure A (⋃₀ c) := by
  intro r hr y hy z hz
  obtain ⟨T,hT⟩ := hn
  obtain ⟨U,hU,-,hu⟩ := chain_mem hc hT Set.univ
    (show z • y ∈ span ((⋃₀ c) ∩ Set.univ) r from by rw [Set.inter_univ];exact hz)
  rw [Set.inter_univ] at hu
  obtain ⟨s,hs,hsr,u,hu,he⟩ := h U hU r hr y hy z hu
  exact ⟨s,hs,hsr,u,move (Set.subset_sUnion_of_mem hU) le_rfl hu,he⟩

end IU1639.NamedGroup.Middle
