import IU13BNativeMSOrdinalPowerPack

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B1.Large
variable {M : ZFCModel.{0}}

/-- Internal Replacement forms one graph of actual ordinal power
presentations over all of the supplied old keys. Its rows are literal
canonical triples, so independent finite constructions choose the same
ordinal and the same original collapse map. -/
theorem native_ordinal_power_bank {k α I BX MU Y Z : M.obj}
    (ko : M.Ordinal k) (wk : M.mem M.omega k) (o : M.Ordinal α)
    (bx : M.Map BX I Y) (mu : M.Map MU I Z)
    (rows : ∀ i, M.mem i I →
      PowerFilter M (M.app BX i) (M.app MU i) ∧
      PowerDecision M (M.app BX i) (M.app MU i) ∧
      CompleteOn M k (M.app MU i) ∧
      ∀ D, M.mem D (M.app MU i) → M.sub D (M.app BX i)) :
    ∃ Stock H, M.Map H I Stock ∧ ∀ i, M.mem i I →
      NativeOrdinalPowerPack M (M.app BX i) (M.app MU i) α (M.app H i) := by
  let P (q : Nat → M.obj) := ∃ b u,
    M.atPair (q 2) (q 1) b ∧ M.atPair (q 3) (q 1) u ∧ NativeOrdinalPowerPack M b u (q 4) (q 0)
  obtain ⟨φ,read⟩ : M.D P := by
    unfold P
    apply D.some
    apply D.some
    exact (D.atPair M 4 3 1).both ((D.atPair M 5 3 0).both
      (native_ordinal_power_pack_definable M 1 0 6 2))
  let params := push BX (push MU (M.env α))
  have encoded i p (ii : M.mem i I) :
      φ.holds M.mem (push p (push i params)) ↔
        NativeOrdinalPowerPack M (M.app BX i) (M.app MU i) α p := by
    refine (read _).trans ?_
    change (∃ b u, M.atPair BX i b ∧ M.atPair MU i u ∧ NativeOrdinalPowerPack M b u α p) ↔ _
    exact ⟨fun ⟨b,u,hb,hu,z⟩ => (map_at bx hb).symm ▸ (map_at mu hu).symm ▸ z,
      fun z => ⟨_,_,(bx.2 _ ii).2,(mu.2 _ ii).2,z⟩⟩
  have pack i (ii : M.mem i I) :
      ∃ p, NativeOrdinalPowerPack M (M.app BX i) (M.app MU i) α p := by
    obtain ⟨f,d,c,s⟩ := rows i ii
    obtain ⟨F,T,L,k⟩ := native_ordinal_power_presentation_actual ko wk o f d c s
    exact ⟨_,F,T,L,_,rfl,rfl,(native_ordinal_power_record_exact s).mpr k⟩
  obtain ⟨Stock,stock⟩ := M.laws.replacement φ params I (by
    intro i ii
    obtain ⟨p,pv⟩ := pack i ii
    exact ⟨p,(encoded i p ii).mpr pv,fun q qv =>
      native_ordinal_power_pack_unique (rows _ ii).2.2.2 ((encoded i q ii).mp qv) pv⟩)
  obtain ⟨H,r⟩ := M.relate I Stock params
    (fun q => ∃ b u, M.atPair (q 2) (q 0) b ∧ M.atPair (q 3) (q 0) u ∧
      NativeOrdinalPowerPack M b u (q 4) (q 1))
    (by
      change M.D (fun q => ∃ b u, M.atPair (q 5) (q 0) b ∧ M.atPair (q 6) (q 0) u ∧
        NativeOrdinalPowerPack M b u (q 7) (q 1))
      apply D.some
      apply D.some
      exact (D.atPair M 7 2 1).both ((D.atPair M 8 2 0).both
        (native_ordinal_power_pack_definable M 1 0 9 3)))
  change M.Rel I Stock H (fun i p => ∃ b u, M.atPair BX i b ∧ M.atPair MU i u ∧
    NativeOrdinalPowerPack M b u α p) at r
  obtain ⟨hm,rr⟩ := r.map (by
    intro i ii
    obtain ⟨p,pv⟩ := pack i ii
    refine ⟨p,(stock p).mpr ⟨_,ii,(encoded i p ii).mpr pv⟩,
      ⟨_,_,(bx.2 _ ii).2,(mu.2 _ ii).2,pv⟩,?_⟩
    rintro q _ ⟨b,u,hb,hu,qv⟩
    exact native_ordinal_power_pack_unique (rows _ ii).2.2.2
      ((map_at bx hb).symm ▸ (map_at mu hu).symm ▸ qv) pv)
  refine ⟨Stock,H,hm,fun i ii => ?_⟩
  obtain ⟨b,u,hb,hu,z⟩ := rr _ ii
  exact (map_at bx hb).symm ▸ (map_at mu hu).symm ▸ z

end IU13B1.Large
