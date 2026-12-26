import FaceCohen1794

/-! The Cohen instance of the real-name count at the end of §17.9.4.
Use the actual coordinate test of the public §16.3.7 module. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794
open Cardinal IU1631 IU1637Cohen EastonBV EastonBV.Name EastonGround
universe u
variable {κ : Cardinal.{u}}

/-- In the regular-open algebra of Add(ω,κ), the real at i has the
public Boolean value bit ℵ₀ (i,n) at n. The upper count uses all names. -/
theorem cohen_real_count (hs : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof) :
    Power.Exact (CohenAlgebra κ) ℵ₀ κ := by
  let r (i : Color κ) : Name (CohenAlgebra κ) := Power.bits (κ := ℵ₀) (fun n => bit ℵ₀ (i,n))
  refine count_reals hs.aleph0_le (power_aleph0 hs hc) (cohen_transfer hs hc) r
    (fun i => Power.bits_sub _) ?_
  intro i j hij
  apply bot_unique
  change roSet (beq (r i) (r j)) ⊆ roSet ⊥
  intro p hp
  have hsmall : #(Prod.snd '' dom p) < ℵ₀ := mk_image_le.trans_lt p.small
  obtain ⟨n,hn⟩ : ∃ n : Color (ℵ₀ : Cardinal.{u}), n ∉ Prod.snd '' dom p := by
    by_contra! h
    have he := (mk_le_mk_of_subset (show Set.univ ⊆ Prod.snd '' dom p from
      fun n _ => h n)).trans_lt hsmall
    rw [mk_univ,show #(Carrier (ℵ₀ : Cardinal.{u})) = ℵ₀ from mk_ord_toType _] at he
    exact he.false
  have hi : (i,n) ∉ dom p := fun h => hn ⟨_,h,rfl⟩
  let t := put le_rfl p (i,n) hi true
  have he : condition t ≤ beq (r i) (r j) :=
    (condition_mono (put_le le_rfl p (i,n) hi true)).trans ((condition_le_iff _ _).mpr hp)
  rw [beq_iff] at he
  have hm := mem_congr_set (z := checked (CohenAlgebra κ) n) (he.trans inf_le_left)
  unfold r at hm
  rw [Power.mem_bits,Power.mem_bits] at hm
  have hb := (le_inf le_rfl (bit_true (put_bit le_rfl p (i,n) hi true))).trans hm
  -- Since t added just (i,n), the public decision test cannot report (j,n).
  rcases Set.mem_insert_iff.mp ((bit_true_iff le_rfl t (j,n)).mp hb) with heq | hold
  · exact (hij (congrArg (fun z => z.1.1) heq.symm)).elim
  · exact (hn ⟨(j,n),mem_dom.mpr ⟨true,hold⟩,rfl⟩).elim

theorem cohen_extension (hk : κ.IsSingular) (hs : κ.IsStrongLimit)
    (hc : ℵ₀ < κ.ord.cof) : AllFaces (CohenAlgebra κ) κ (theta κ.ord.cof) :=
  from_transfer hk hs hc (cohen_transfer hs hc) (cohen_real_count hs hc)

end IU1794
end
#print axioms IU1794.cohen_real_count
#print axioms IU1794.cohen_extension
