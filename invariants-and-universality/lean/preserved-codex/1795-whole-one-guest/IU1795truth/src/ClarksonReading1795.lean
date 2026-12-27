import ClarksonPredicates1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Forcing
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary IU1795.Ordinary.Fourth IU1795.Ordinary.Weight
open IU1795.Ordinary.Normalize IU1795.Ordinary.Cauchy IU1795.Ordinary.Scalar
open IU1795.Ordinary.Banach IU1795.Ordinary.Density
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O : S.{u}}

variable {s : Scene M B} {a b c i j k z f X e m r o D Z K T : S.{u}}
  {d g : Weight.Raw.{u}}
set_option maxHeartbeats 1600000

variable {L : Line s.V s.N X} (ops : Operations L)

variable {q Y h ν t : S.{u}}

theorem readComparison (u : Comparison ops q ν t a b i j) :
    Here.comparison s X ops.powers ν q ops.plus ops.times ops.order t a b i j := by
  obtain ⟨a',b',i',j',v,w,z,A,B',I,J,e₁,e₂,e₃,e₄⟩ := u
  obtain ⟨ha,hb,hv⟩ := s.triple ops.add.1 e₁
  obtain ⟨hi,hj,hw⟩ := s.triple ops.add.1 e₂
  exact ⟨_,ha,_,hb,_,hi,_,hj,_,hv,_,hw,_,(s.edge ops.mul.1 e₃).2,A,B',I,J,e₁,e₂,e₃,e₄⟩

theorem readClarkson (hm : m ∈ s.V) (hr : r ∈ s.V) (hh : h ∈ s.V)
    (u : CodedClarkson ops q Y m r h ν) :
    Here.clarkson s X ops.order ops.rational ops.plus ops.times ops.powers q Y m r h ν := by
  intro a ha b hb
  obtain ⟨_,ht,l,_,_,_,_,_,e₁,e₂,e₃,e₄,e₅,c⟩ := u a ha b hb
  exact ⟨_,ht,l,_,(s.edge hr e₁).2,_,(s.edge hm e₂).2,_,(s.edge hm e₃).2,
    _,(s.edge hh e₄).2,_,(s.edge hh e₅).2,e₁,e₂,e₃,e₄,e₅,readComparison ops c⟩

theorem readRealGuest (u : RealGuest ops q K T) :
    Here.realGuest s X ops.order ops.rational ops.plus ops.times ops.powers T K q := by
  obtain ⟨Y,P,v,m,r,Z,D,o,w,complete,l,p,omitG,α,grp,vec,ev,h,ν,act,meas,law,_⟩ := u
  exact ⟨_,ev.space,_,s.down ev.space ev.unit,_,ev.plus,_,ev.minus,_,w.sound.topology,
    _,ev.distance,_,ev.values,_,act.inside,_,meas.1,guestReading w complete l p omitG,
    vectorLaws ops act,readNorm meas,readHomogeneous ops act meas,
    readClarkson ops ev.plus ev.minus act.inside law⟩

theorem readGuests (u : PrimeWithOrder s.V s.N K T 2 ∧
    (∀ q : ℕ, q.Prime → PrimeWithOrder s.V s.N K T q) ∧
    ∀ p ∈ X, 2 < L.val p → RealGuest ops p K T) :
    Here.allGuests s X ops.order ops.rational ops.plus ops.times ops.powers T K := by
  refine ⟨⟨readsPrime u.1,fun n hn => readsPrime (u.2.1 n hn)⟩,fun p hp r =>
    readRealGuest ops (u.2.2 p hp ?_)⟩
  have v := ((L.reads _ hp).2 2).mp r
  simpa only [Rat.cast_ofNat] using v

theorem presentedResult (c : Frame s.V s.m) (o : OneGuest M s.V κ θ) :
    Here.presented s (segment M κ) (segment M θ) (segment M (2 ^ κ)) := by
  obtain ⟨_,L,v,_,all⟩ := o.2.2.2 s.N
  exact ⟨_,L.inside,_,v.lt.1,_,v.rationalIn,_,v.add.1,_,v.mul.1,_,v.pow.1,
    readField v c,fun _ ht h l => readGuests v (all _ (readFamily ht |>.mp h) l)⟩

end IU1795.Forcing
end
