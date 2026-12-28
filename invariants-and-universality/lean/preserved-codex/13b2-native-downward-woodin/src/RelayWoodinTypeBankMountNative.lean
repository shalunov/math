import RelayTypeBankRankBoundNative
import RelayReachabilityGlobalNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

theorem inaccessible_no_last_rank {V : ZFCModel.{0}} {δ : V.obj}
    (h : Inaccessible V δ) :
    ∀ α, V.mem α δ → V.mem (V.succ α) δ := by
  intro α aδ
  have ord := h.1.1
  have so := ordinal_succ_native (ord_mem ord aδ)
  have not_eq : V.succ α ≠ δ := by
    intro eq
    obtain ⟨R,r⟩ := V.relate V.omega δ (V.env α) (fun s => s 1 = s 2) (by sets16410)
    change V.Rel V.omega δ R (fun _ x => x = α) at r
    obtain ⟨m,mm⟩ := r.map (by
      intro i hi
      exact ⟨α,aδ,rfl,fun _ _ e => e⟩)
    apply h.2.2.1.2.2 _ h.2.1
    refine ⟨R,m,fun x xd => ⟨V.empty,V.laws.infinity.1.1,?_⟩⟩
    rcases (V.mem_succ _ _).mp (eq.symm ▸ xd) with lt|same
    · exact .inr ((mm _ V.laws.infinity.1.1).symm ▸ lt)
    · exact .inl (same.trans (mm _ V.laws.infinity.1.1).symm)
  rcases ord_trichotomy_native so ord with eq | lt | lt
  · exact False.elim (not_eq eq)
  · exact lt
  · rcases (V.mem_succ _ _).mp lt with da|da
    · exact False.elim (not_self _ _ (ord.1 _ aδ _ da))
    · exact False.elim (not_self _ _ (da ▸ aδ))

/-- The original Woodin hierarchy supplies the actual rank bound for the
bank made of a ranked syntax stock and ordinal language indices. The
same internally coded bank is used for all requested strengths. -/
theorem woodin_type_bank_at_ordinal_indices
    {V : ZFCModel.{0}} {δ : V.obj} (wood : Woodin V δ) :
    ∃ W, levels V δ W ∧
      ∀ I Codes L S a P, V.sub I δ → V.sub Codes (V.app W δ) →
        V.Map L I (V.power Codes) → V.Product Codes I P →
        ∃ B H κ, V.Map B I (V.power Codes) ∧ V.sub H (V.app W δ) ∧
          (∀ i, V.mem i I → typeTruth V (V.app L i) S a (V.app B i)) ∧
          (∀ c i, V.mem (V.ordered c i) H ↔
            V.mem i I ∧ V.mem c (V.app L i) ∧ V.mem (V.ordered c a) S) ∧
          V.mem κ δ ∧ V.Card κ ∧ V.mem V.omega κ ∧
          ∀ l, V.mem κ l → V.mem l δ → Strength V δ H κ l := by
  obtain ⟨di,W,h,wood'⟩ := wood
  refine ⟨W,h,?_⟩
  intro I Codes L S a P iδ cW ls pr
  obtain ⟨B,H,m,sub,bt,read⟩ := actual_rank_type_bank (S := S) (a := a) ls pr
  have iW : V.sub I (V.app W δ) := fun i hi =>
    h.ordinals di.1.1 (at_top _ _) _ (iδ _ hi)
  have pW := product_sub_limit_rank h di.1.1 (inaccessible_no_last_rank di) cW iW pr
  have hW : V.sub H (V.app W δ) := fun p hp => pW _ (sub _ hp)
  obtain ⟨κ,kd,kc,ok,z⟩ := wood' H hW
  exact ⟨B,H,κ,m,hW,bt,read,kd,kc,ok,z⟩

end IU13B2.Dyadic.InternalTree.Loom
