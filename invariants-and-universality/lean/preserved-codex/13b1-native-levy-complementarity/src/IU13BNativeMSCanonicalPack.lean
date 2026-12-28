import IU13BNativeMSStageIdentity

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem canonical_pack_stage_unique {κ J V A B P P' : M.obj}
    (jm : M.Map J M.omega V)
    (pow : ∀ i, M.mem i M.omega → PowerScope M i κ (M.app J i) ∧
      ∃ X, SupportStock M i κ X ∧ PowerFilter M X (M.app J i))
    (p : PackStage M κ M.omega J A B P)
    (p' : PackStage M κ M.omega J A B P') : P = P' := by
  obtain ⟨i,X,Y,f,ν,_,_,_,iw,rfl,rfl,rfl,rfl,d⟩ := p
  obtain ⟨i',X',Y',f',ν',_,_,_,iw',rfl,rfl,rfl,rfl,d'⟩ := p'
  have read {n S T g U} (nw : M.mem n M.omega) (h : DefLabelStage M κ J A B n S T g U) :
      SortedLabelStage M κ J n A B S T g U ∧
      (∀ D, M.mem D U ↔ M.sub D T ∧ LargePull M S (M.app J n) g D) := by
    obtain ⟨scope,S',ks,fil⟩ := pow _ nw
    have e : S' = S := M.laws.ext _ _ (fun a => (ks a).trans (h.1 a).symm)
    exact (label_stage_code_exact nw jm (e ▸ fil) scope).mp h
  have ord n (nw : M.mem n M.omega) : M.Ordinal n := by
    have nt := M.omega_ord.2.1 _ nw
    exact ⟨nt,fun a an => M.omega_ord.2.1 _ (M.omega_ord.1 _ nw _ an),
      fun a b an bn => M.omega_ord.2.2 _ _ (M.omega_ord.1 _ nw _ an) (M.omega_ord.1 _ nw _ bn)⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := sorted_stage_is_literal
    (ord _ iw) (ord _ iw')
    (read iw d).1 (read iw' d').1 (read iw d).2 (read iw' d').2
  rfl

theorem actual_stage_bank_from_cuts {κ J V I D E A B : M.obj}
    (jm : M.Map J M.omega V)
    (pow : ∀ i, M.mem i M.omega → PowerScope M i κ (M.app J i) ∧
      ∃ X, SupportStock M i κ X ∧ PowerFilter M X (M.app J i))
    (am : M.Map A I D) (bm : M.Map B I E)
    (existsPack : ∀ i, M.mem i I → ∃ p, PackStage M κ M.omega J (M.app A i) (M.app B i) p) :
    ∃ Stock F, M.Map F I Stock ∧ ∀ i, M.mem i I →
      PackStage M κ M.omega J (M.app A i) (M.app B i) (M.app F i) := by
  let P := fun q : Nat → M.obj => ∃ a b,
    M.atPair (q 2) (q 1) a ∧ M.atPair (q 3) (q 1) b ∧ PackStage M (q 4) (q 5) (q 6) a b (q 0)
  obtain ⟨φ,sem⟩ : M.D P := by
    unfold P PackStage DefLabelStage SupportStock SupportMap DefWordRead LargePull
    sets16410
  let params := push A (push B (push κ (push M.omega (M.env J))))
  have form i p : φ.holds M.mem (push p (push i params)) ↔
      ∃ a b, M.atPair A i a ∧ M.atPair B i b ∧ PackStage M κ M.omega J a b p := sem _
  have iffPack i p (ii : M.mem i I) : φ.holds M.mem (push p (push i params)) ↔
      PackStage M κ M.omega J (M.app A i) (M.app B i) p := by
    rw [form]
    exact ⟨fun ⟨a,b,aa,bb,z⟩ => (map_at am aa).symm ▸ (map_at bm bb).symm ▸ z,
      fun z => ⟨_,_,(am.2 _ ii).2,(bm.2 _ ii).2,z⟩⟩
  obtain ⟨Stock,st⟩ := M.laws.replacement φ params I (by
    intro i ii
    obtain ⟨p,h⟩ := existsPack _ ii
    exact ⟨p,(iffPack _ _ ii).mpr h,fun z hz =>
      canonical_pack_stage_unique jm pow ((iffPack _ _ ii).mp hz) h⟩)
  obtain ⟨F,r⟩ := M.relate I Stock params
    (fun q => ∃ a b, M.atPair (q 2) (q 0) a ∧ M.atPair (q 3) (q 0) b ∧
      PackStage M (q 4) (q 5) (q 6) a b (q 1))
    (by unfold PackStage DefLabelStage SupportStock SupportMap DefWordRead LargePull; sets16410)
  change M.Rel I Stock F (fun i p => ∃ a b, M.atPair A i a ∧ M.atPair B i b ∧
    PackStage M κ M.omega J a b p) at r
  obtain ⟨fm,read⟩ := r.map (by
    intro i ii
    obtain ⟨p,h⟩ := existsPack _ ii
    refine ⟨p,(st _).mpr ⟨_,ii,(iffPack _ _ ii).mpr h⟩,⟨_,_,(am.2 _ ii).2,(bm.2 _ ii).2,h⟩,?_⟩
    rintro z _ ⟨a,b,aa,bb,t⟩
    exact canonical_pack_stage_unique jm pow ((map_at am aa).symm ▸ (map_at bm bb).symm ▸ t) h)
  refine ⟨Stock,F,fm,fun i ii => ?_⟩
  obtain ⟨a,b,aa,bb,h⟩ := read _ ii
  exact (map_at am aa).symm ▸ (map_at bm bb).symm ▸ h

end IU13B1.Large
