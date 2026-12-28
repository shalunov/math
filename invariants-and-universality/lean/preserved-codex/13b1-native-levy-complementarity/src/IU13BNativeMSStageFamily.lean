import IU13BNativeMSStageCode

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem finite_stage_family {κ J Q R d VS VO VJ S O : M.obj}
    (sm : M.Map S M.omega VS) (om : M.Map O M.omega VO)
    (dm : M.Map d Q M.omega) (di : M.InjOn d Q)
    (r : M.Rel Q Q R (KBLtWord M))
    (tot : ∀ a b, M.mem a Q → M.mem b Q → a = b ∨ M.atPair R a b ∨ M.atPair R b a)
    (cut : ∀ n, M.mem n M.omega → NumberCut M Q d n (M.app S n) ∧
      OrderCut M R (M.app S n) (M.app O n))
    (power : ∀ i, M.mem i M.omega → PowerScope M i κ (M.app J i) ∧
      LargePred M (M.app J i) (IncreasingWord M i) ∧
      ∃ X, (∀ t, M.mem t X ↔ M.Map t i κ) ∧ PowerFilter M X (M.app J i))
    (jm : M.Map J M.omega VJ) :
    ∃ Stock F, M.Map F M.omega Stock ∧ ∀ i, M.mem i M.omega →
      PackStage M κ M.omega J (M.app S i) (M.app O i) (M.app F i) := by
  let U := M.sUnion (M.pair M.omega Q)
  have umb a (ha : M.mem a M.omega) : M.mem a U :=
    (M.laws.union_spec _ _).mpr ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),ha⟩
  have uq a (ha : M.mem a Q) : M.mem a U :=
    (M.laws.union_spec _ _).mpr ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),ha⟩
  obtain ⟨W,w⟩ := M.cartesian U κ
  let Kn := M.power W
  let SS := M.power Kn
  obtain ⟨Z,z⟩ := M.cartesian Kn Kn
  obtain ⟨B₁,b₁⟩ := M.cartesian (M.power Z) (M.power SS)
  obtain ⟨B₂,b₂⟩ := M.cartesian SS B₁
  obtain ⟨B₃,b₃⟩ := M.cartesian SS B₂
  obtain ⟨Stock,stack⟩ := M.cartesian M.omega B₃
  obtain ⟨F,e⟩ := M.relate M.omega Stock
    (push κ (push M.omega (push J (push S (M.env O)))))
    (fun q => ∃ A B, M.atPair (q 5) (q 0) A ∧ M.atPair (q 6) (q 0) B ∧
      PackStage M (q 2) (q 3) (q 4) A B (q 1))
    (by unfold PackStage DefLabelStage SupportStock SupportMap DefWordRead LargePull; sets16410)
  change M.Rel M.omega Stock F (fun n c => ∃ A B, M.atPair S n A ∧ M.atPair O n B ∧
    PackStage M κ M.omega J A B c) at e
  obtain ⟨F',fm,Fp⟩ := select e (by
    intro n nw
    obtain ⟨i,X,Y,p,ν,iw,stage,νp⟩ := exact_sorted_label_stage nw dm di
      (cut _ nw).1 (cut _ nw).2 r tot power
    obtain ⟨scope,_,Xs,x,f⟩ := power _ iw
    have eq : Xs = X := M.laws.ext _ _ (fun t => (x t).trans (stage.words t).symm)
    subst Xs
    have wordIn t (tx : M.mem t X) : M.mem t Kn := by
      apply (M.laws.power_spec _ _).mpr
      intro a aa
      obtain ⟨j,k,ji,kκ,rfl⟩ := (supportMap_iff.mpr ((stage.words _).mp tx)).1 _ aa
      exact (w _).mpr ⟨_,_,umb _ (M.omega_ord.1 _ iw _ ji),kκ,rfl⟩
    have labelIn t (ty : M.mem t Y) : M.mem t Kn := by
      apply (M.laws.power_spec _ _).mpr
      intro a aa
      obtain ⟨b,k,bi,kκ,rfl⟩ := (supportMap_iff.mpr ((stage.labels _).mp ty)).1 _ aa
      exact (w _).mpr ⟨_,_,uq _ (((cut _ nw).1 b).mp bi).1,kκ,rfl⟩
    have xS : M.mem X SS := (M.laws.power_spec _ _).mpr wordIn
    have yS : M.mem Y SS := (M.laws.power_spec _ _).mpr labelIn
    have pZ : M.mem p (M.power Z) := by
      apply (M.laws.power_spec _ _).mpr
      intro a aa
      obtain ⟨t,b,tx,by',rfl⟩ := (supportMap_iff.mpr stage.labelMap).1 _ aa
      exact (z _).mpr ⟨_,_,wordIn _ tx,labelIn _ by',rfl⟩
    have nr : M.mem ν (M.power SS) := by
      apply (M.laws.power_spec _ _).mpr
      intro D dν
      exact (M.laws.power_spec _ _).mpr (fun t td => labelIn _ (((νp _).mp dν).1 _ td))
    have pack1 := (b₁ _).mpr ⟨p,ν,pZ,nr,rfl⟩
    have pack2 := (b₂ _).mpr ⟨Y,_,yS,pack1,rfl⟩
    have pack3 := (b₃ _).mpr ⟨X,_,xS,pack2,rfl⟩
    refine ⟨_,(stack _).mpr ⟨i,_,iw,pack3,rfl⟩,_,_,(sm.2 _ nw).2,(om.2 _ nw).2,?_⟩
    exact ⟨i,X,Y,p,ν,_,_,_,iw,rfl,rfl,rfl,rfl,
      (label_stage_code_exact iw jm f scope).mpr ⟨stage,νp⟩⟩)
  refine ⟨Stock,F',fm,fun i iw => ?_⟩
  obtain ⟨A,B,a,b,h⟩ := Fp _ iw
  rw [←map_at sm a,←map_at om b] at h
  exact h

end IU13B1.Large
