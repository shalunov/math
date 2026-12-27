import ProductBinary1639

/-! Every ordinal value has a signed name bounding all its Cohen
possibilities below a regular uncountable target. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle
variable {P Q : Type} [Preorder P] [Preorder Q] {X Y : Type}

variable {ψ ρ : Cardinal.{0}}

theorem bound_index (cl : SparseSpectrum.ClosedBelow ℵ₁ P)
    (cc : Ccc Q) (hr : ψ.IsRegular) (hu : ℵ₀ < ψ)
    (t : Index (PosetRO (P × Q)) (Slot ψ)) :
    ∃ u : Index (PosetRO P) (Slot ψ), ∀ b x, b < x →
      Disjoint (fstB P Q (u.piece b)) (t.piece x) := by
  classical
  let : Nonempty (Slot ψ) := ⟨zeroSlot hu.le⟩
  let N := Index (PosetRO Q) (Slot ψ)
  let : Nonempty N := ⟨IU1631.pureColor _ (zeroSlot hu.le)⟩
  obtain ⟨a,ha⟩ := encode cl cc id Function.surjective_id t
  have h (v : N) : ∃ b : Slot ψ, ∀ x > b, v.piece x = ⊥ := by
    obtain ⟨b,hb⟩ := cardinalOrder_bounded_image hr
      ((partition_countable (completion_ccc cc) v).trans_lt hu) Subtype.val
    exact ⟨b,fun x hx => by
      by_contra hn
      exact hx.not_ge (hb ⟨⟨x,hn⟩,rfl⟩)⟩
  choose f hf using h
  let W (b : Slot ψ) := ⨆ v : {v : N // f v = b}, a.piece v.val
  have hW : ⊤ ≤ ⨆ b, W b := a.total.ge.trans
    (iSup_le fun v => le_iSup_of_le (f v) (le_iSup_of_le ⟨v,rfl⟩ le_rfl))
  obtain ⟨u,hu'⟩ := Index.select W hW
  refine ⟨u,fun b x hx => disjoint_iff_inf_le.mpr ?_⟩
  have hb := OrderHomClass.mono (fstB P Q) ((top_inf_eq _).ge.trans (hu' b))
  apply (inf_le_inf_right _ hb).trans
  unfold W
  rw [map_iSup,iSup_inf_eq]
  refine iSup_le fun v => (ha v.val x).trans ?_
  change sndB P Q (v.val.piece x) ≤ ⊥
  rw [hf v.val x (v.property.trans_lt hx),map_bot]

theorem protect_product (cl : SparseSpectrum.ClosedBelow ℵ₁ P)
    (cc : Ccc Q) (hr : ψ.IsRegular) (hu : ℵ₀ < ψ)
    (hp : Protects P (Slot ψ) ρ) : Protects (P × Q) (Slot ψ) ρ := by
  intro J hJ F ht hd
  choose u hu' using fun j => bound_index cl cc hr hu
    (⟨F j,ht j,fun _ _ e => hd j _ _ e⟩ : Index _ (Slot ψ))
  have he := hp J hJ (fun j => (u j).piece) (fun j => (u j).total)
    (fun j _ _ e => (u j).apart e)
  have h0 := congrArg (fstB P Q) he
  rw [map_bot] at h0
  apply bot_unique
  apply le_trans _ h0.le
  unfold CofEvent
  simp only [map_iInf,map_iSup]
  apply iInf_mono
  intro b
  refine iSup_mono fun j => iSup_le fun x => ?_
  apply split_at (imageIndex (fstB P Q) (u j))
  intro y
  by_cases hy : b < y
  · exact inf_le_right.trans (le_iSup (fun z : Set.Ioi b => fstB P Q ((u j).piece z.val))
      ⟨y,hy⟩)
  exact (disjoint_iff_inf_le.mp (hu' j y x.val ((not_lt.mp hy).trans_lt x.property)).symm).trans
    bot_le

theorem first_protection (h : GCH.{0}) {g : Gates} (a : First g) :
    IU1635.RegularProtection g.Full := by
  have cl : SparseSpectrum.ClosedBelow ℵ₁ {x : g.Full // True} := by
    intro o ho f hf
    obtain ⟨x,hx⟩ := a.fusion o ho (fun i => (f i).val) (fun _ _ e => hf e)
    exact ⟨⟨x,trivial⟩,hx⟩
  have hcc : IU1635.CC g.Full (Order.succ ℵ₁) := Eq.mp (congrArg (IU1635.CC g.Full) succ_one.symm) a.chain
  exact fun {_ _} hψ hρ => lockedBlock_protects_of_middle (fun _ : g.Full => True)
    (fun p => ⟨⟨p,trivial⟩,le_rfl⟩) cl hcc
    (full_protects_gch isRegular_aleph_one h a.cc) hψ hρ

theorem product_preserves (h : GCH.{0}) {g : Gates} (a : First g) :
    IU1635.Preserves (g.Full × Columns) := by
  apply IU1635.RegularProtection.preserves
  intro ρ ψ hψ hρ
  by_cases hu : ℵ₀ < ψ
  · exact protect_product a.fusion (IU1637Cohen.chainCondition isRegular_aleph0
      (powerlt_aleph0 le_rfl).le) hψ hu (first_protection h a hψ hρ)
  apply Protects.of_closedBelow hψ hρ (hρ.trans_le (not_lt.mp hu))
  intro o ho f hf
  obtain ⟨p,hp⟩ := a.fusion o (ho.trans aleph0_lt_aleph_one) (fun i => (f i).1)
    (fun _ _ e => (hf e).1)
  obtain ⟨q,hq⟩ := IU1637Cohen.closedBelow isRegular_aleph0 o ho (fun i => (f i).2)
    (fun _ _ e => (hf e).2)
  exact ⟨(p,q),fun i => ⟨hp i,hq i⟩⟩

end IU1639.NamedGroup.Successive
