import IU1635Defs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}

theorem Hyp.omega (h : Hyp Λ θ ν) : ℵ₀ ≤ Λ :=
  h.next.symm ▸ h.reg.aleph0_le.trans (le_succ ν)

theorem Hyp.big (h : Hyp Λ θ ν) : ℵ₀ ≤ θ := h.omega.trans h.large.le

theorem Hyp.sm (h : Hyp Λ θ ν) : ν ^< ν ≤ ν :=
  (DeltaCount.regular_small_power_of_local_gch h.reg (fun b hb _ => h.gch b hb)).le

theorem Hyp.nu (h : Hyp Λ θ ν) : ν < Λ := h.next.symm ▸ lt_succ _

theorem prod_bound {X Y : Type u} (h : ℵ₀ ≤ θ) (hx : #X ≤ θ) (hy : #Y ≤ θ) :
    #(X × Y) ≤ θ := by
  rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  exact (mul_le_max _ _).trans (max_le (max_le hx hy) h)

theorem union_bound {X I : Type u} {f : I → Set X} (h : ℵ₀ ≤ θ) (hi : #I ≤ θ)
    (hf : ∀ i, #(f i) ≤ θ) : #(⋃ i, f i) ≤ θ :=
  (mk_iUnion_le _).trans ((mul_le_max _ _).trans (max_le (max_le hi (ciSup_le' hf)) h))

theorem Hyp.smallSets (h : Hyp Λ θ ν) {X : Type u} (hx : #X ≤ θ) :
    #{s : Set X // #s ≤ Λ} ≤ θ :=
  (mk_bounded_set_le X Λ).trans ((power_le_power_right (max_le hx h.big)).trans h.power.le)

theorem row_bound (h : Hyp Λ θ ν) {c : Cardinal.{u}} (hc : c ≤ Λ) (hr : c.IsRegular) :
    #(Row (Stage θ) (Stage Λ) c) ≤ θ := by
  let R := Row (Stage θ) (Stage Λ) c
  let pts (p : R) : Set (Stage θ × Stage Λ) := {z | z.2 ∈ p.value z.1}
  have hs (p : R) : #(pts p) ≤ Λ := by
    have sub : pts p ⊆ p.dom ×ˢ payload p :=
      fun z hz => ⟨membership_implies_active hz, mem_iUnion.2 ⟨z.1,hz⟩⟩
    apply (mk_le_mk_of_subset sub).trans
    rw [mk_setProd]
    exact (mul_le_max _ _).trans
      (max_le (max_le (p.dom_small.le.trans hc) ((payload_card_lt hr p).le.trans hc)) h.omega)
  let f (p : R) : {s : Set (Stage θ) // #s ≤ Λ} ×
      {s : Set (Stage θ × Stage Λ) // #s ≤ Λ} :=
    (⟨p.dom,p.dom_small.le.trans hc⟩, ⟨pts p,hs p⟩)
  have hi : Function.Injective f := by
    intro p q e
    have he : pts p = pts q := congrArg (fun z => z.2.val) e
    refine Row.ext (congrArg (fun z => z.1.val) e) ?_
    funext a
    exact Set.ext fun b => Set.ext_iff.mp he (a,b)
  exact (mk_le_of_injective hi).trans (prod_bound h.big (h.smallSets (mk_ord_toType θ).le)
    (h.smallSets (prod_bound h.big (mk_ord_toType θ).le ((mk_ord_toType Λ).trans_le h.large.le))))

theorem prep_size (h : Hyp Λ θ ν) : #(Q Λ θ ν) = θ := by
  apply le_antisymm
  · have hr : Λ.IsRegular := h.next.symm ▸ isRegular_succ h.reg.aleph0_le
    exact (mk_subtype_le _).trans
      (prod_bound h.big (row_bound h le_rfl hr) (row_bound h h.nu.le h.reg))
  · let oneRow (a : Stage θ) : Row (Stage θ) (Stage Λ) Λ :=
      ⟨{a},fun _ => ∅,by rw [mk_singleton]; exact one_lt_aleph0.trans_le h.omega,
        fun _ => by simpa using aleph0_pos.trans_le h.omega, fun _ _ => rfl⟩
    let f (a : Stage θ) : Q Λ θ ν :=
      ⟨(oneRow a,LockedRows.empty (aleph0_pos.trans_le h.reg.aleph0_le)), fun _ => empty_subset _⟩
    have hi : Function.Injective f := fun _ _ e =>
      singleton_injective (congrArg (fun z => z.val.1.dom) e)
    exact (mk_ord_toType θ).symm.trans_le (mk_le_of_injective hi)

theorem prep_closed (h : Hyp Λ θ ν) : SparseSpectrum.ClosedBelow ν (Q Λ θ ν) := by
  rw [h.next]
  exact coherent_rows_closed_short h.reg

/-- Activate every lower row upstairs, then exchange the components.
This is the dense part to which the two-tier chain-condition proof applies. -/
theorem prep_cc (h : Hyp Λ θ ν) :
    DeltaCount.ChainCondition (succ Λ) (@SparseNames.Compatible (Q Λ θ ν) _) := by
  rw [h.next]
  let U := Stage (succ ν)
  let R := TwoTier (Stage θ) U ν (succ ν)
  let top (p : Prep θ ν) := insertDomain p.val.1
    (subset_union_left (t := p.val.2.dom))
    ((mk_union_le _ _).trans_lt (add_lt_of_lt (h.reg.aleph0_le.trans (le_succ ν))
      p.val.1.dom_small (p.val.2.dom_small.trans (lt_succ ν))))
  let f (p : Prep θ ν) : R := ⟨(p.val.2,top p),subset_union_right,p.property⟩
  have hcc := twoTier_chain_condition (A := Stage θ) h.reg.aleph0_le
    (h.gch ν h.reg.aleph0_le) (mk_ord_toType (succ ν)).le
  apply DeltaCount.cc_of_stage
  intro a
  obtain ⟨i,j,hn,r,hi,hj⟩ := DeltaCount.stage_of_cc hcc
    (fun x => ⟨x,⟨le_rfl,le_rfl⟩,le_rfl,le_rfl⟩) (fun i => f (a i))
  exact ⟨i,j,hn,⟨(r.val.2,r.val.1),r.property.2⟩,
    ⟨hi.2.trans (insertDomain_le _ subset_union_left _),hi.1⟩,hj.2.trans (insertDomain_le _ subset_union_left _),hj.1⟩

def RegularProtection (P : Type u) [Preorder P] : Prop :=
  ∀ {ρ ψ : Cardinal.{u}}, ψ.IsRegular → ρ < ψ → Protects P (Stage ψ) ρ

theorem prep_protects (h : Hyp Λ θ ν) : RegularProtection (Q Λ θ ν) := by
  have cc := prep_cc h
  rw [h.next] at cc ⊢
  let P := Prep θ ν
  have hc : SparseSpectrum.ClosedBelow ν {p : P // True} := by
    intro o ho a ha
    obtain ⟨p,hp⟩ := coherent_rows_closed_short h.reg o ho (fun i => (a i).val)
      (fun _ _ hi => ha hi)
    exact ⟨⟨p,trivial⟩,hp⟩
  exact fun {_ _} hψ hρ => lockedBlock_protects_of_middle (fun _ : P => True)
    (fun p => ⟨⟨p,trivial⟩,le_rfl⟩) hc cc
    (coherent_preparation_middle_protection h.reg h.sm) hψ hρ

end IU1635
