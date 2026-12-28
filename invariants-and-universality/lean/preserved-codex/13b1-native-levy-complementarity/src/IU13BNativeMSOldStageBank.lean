import IU13BNativeMSPrefixCutBank

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Large
variable {M : ZFCModel.{0}}

theorem old_full_rejection_label_bank {κ F π i q T d J V : M.obj}
    (word : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (jm : M.Map J M.omega V)
    (pow : ∀ n, M.mem n M.omega →
      PowerScope M n κ (M.app J n) ∧ LargePred M (M.app J n) (IncreasingWord M n) ∧
      ∃ X, (∀ t, M.mem t X ↔ M.Map t n κ) ∧ PowerFilter M X (M.app J n)) :
    ∃ Keys A B Z Stock G, M.Product M.omega (M.power M.omega) Keys ∧
      M.Map A Keys (M.power F) ∧ M.Map B Keys (M.power Z) ∧ M.Map G Keys Stock ∧
      ∀ n u, M.mem n M.omega → real M u →
      ExactRawCut M F π i q T d M.omega M.one M.empty u n (M.app A (M.ordered n u)) ∧
      ExactRawOrder M M.omega (M.app A (M.ordered n u)) (M.app B (M.ordered n u)) ∧
      PackStage M κ M.omega J (M.app A (M.ordered n u)) (M.app B (M.ordered n u))
        (M.app G (M.ordered n u)) := by
  obtain ⟨Keys,keys⟩ := M.cartesian M.omega (M.power M.omega)
  obtain ⟨A,B,Z,am,bm,cuts⟩ := actual_old_prefix_cut_bank M F π i q T d _ keys
  have pack s (ss : M.mem s Keys) : ∃ p, PackStage M κ M.omega J (M.app A s) (M.app B s) p := by
    obtain ⟨n,u,nw,ur,rfl⟩ := (keys _).mp ss
    obtain ⟨Q,p⟩ := exists_passingWords M F π i q T M.omega M.empty u M.empty M.empty
    obtain ⟨R,r,tot,_,_⟩ := raw_nor_kb_order word p
    have qF : M.sub Q F := fun a aq => ((p _).mp aq).1
    obtain ⟨D,dr⟩ := M.relate Q M.omega (M.env d)
      (fun s => M.atPair (s 2) (s 0) (s 1)) (by sets16410)
    change M.Rel Q M.omega D (M.atPair d) at dr
    obtain ⟨dM,dQ⟩ := dr.map (by
      intro a aq
      have v := dm.2 _ (qF _ aq)
      exact ⟨_,v.1,v.2,fun _ _ h => (map_at dm h).symm⟩)
    have dI : M.InjOn D Q := fun a b aq bq h => di _ _ (qF _ aq) (qF _ bq)
      ((map_at dm (dQ _ aq)).trans (h.trans (map_at dm (dQ _ bq)).symm))
    have nc : NumberCut M Q D n (M.app A (M.ordered n u)) := fun a =>
      (((cuts _ _ nw ur).1 a).trans
        (and_congr (def_ms_passing_exact p) Iff.rfl)).trans
      (and_congr_right (fun aq => exists_congr (fun j => and_congr_right
        (fun jw => (dr.2 _ _ aq (M.omega_ord.1 _ nw _ jw)).symm))))
    have oc : OrderCut M R (M.app A (M.ordered n u)) (M.app B (M.ordered n u)) := by
      intro a
      refine ((cuts _ _ nw ur).2 a).trans ?_
      exact exists_congr fun x => exists_congr fun y => and_congr_right fun xa =>
        and_congr_right fun ya => and_congr_right fun _ => def_kb_iff.trans
          (r.2 _ _ ((nc _).mp xa).1 ((nc _).mp ya).1).symm
    obtain ⟨l,X,Y,f,ν,lw,stage,μ⟩ := exact_sorted_label_stage nw dM dI nc oc r tot pow
    obtain ⟨scope,_,Xs,x,fil⟩ := pow _ lw
    have eq : Xs = X := M.laws.ext _ _ (fun t => (x t).trans (stage.words t).symm)
    exact ⟨_,l,X,Y,f,ν,_,_,_,lw,rfl,rfl,rfl,rfl,
      (label_stage_code_exact lw jm (eq ▸ fil) scope).mpr ⟨stage,μ⟩⟩
  obtain ⟨Stock,G,gm,read⟩ := actual_stage_bank_from_cuts jm
    (fun n nw => by
      obtain ⟨s,_,X,x,f⟩ := pow _ nw
      exact ⟨s,X,fun a => (x a).trans supportMap_iff.symm,f⟩) am bm pack
  refine ⟨Keys,A,B,Z,Stock,G,keys,am,bm,gm,fun n u nw ur => ?_⟩
  exact ⟨(cuts _ _ nw ur).1,(cuts _ _ nw ur).2,read _ ((keys _).mpr ⟨_,_,nw,ur,rfl⟩)⟩

end IU13B1.NativeProjection
