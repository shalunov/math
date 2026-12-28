import IU13BStretchAgenda

namespace IU13B1.Stretch
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3500000
open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G Z : Set M.obj} {I : N.obj}
open Cross InternalTree.Construction InternalTree InternalTree.Reading InternalTree.SyntaxAll
open IU13B1.Sparse IU13B1.Motion
variable {yes : Bool} {θ : Formula} {π τ σ δ : M.obj}


variable (v₀ : Projection M C E S R π)

variable {B' L' H' : N.obj} (v' : Fibre ι C E π G B' L') (g : Induced M T S R G)
    (cp : Closed M T C E S R π)

structure Done (N : ZFCModel.{0}) (B L w t H : N.obj) : Prop where
  start : N.mem t H
  inside : N.sub H B
  up : ∀ p, N.mem p H → ∀ q, N.atPair L p q → N.mem q H
  dir : ∀ p, N.mem p H → ∀ q, N.mem q H → ∃ r, N.mem r H ∧ N.atPair L r p ∧ N.atPair L r q
  resolves : ∀ i, N.mem i N.omega → ∃ p, N.mem p H ∧ N.mem p (N.app w i)

include v₀ v' g cp in
theorem Fibre.run (k' : Agenda M T C E S R π w) (ht : M.mem t C) (it : M.app π t ∈ G) :
    ∃ H, Done N B' L' (ι.j w) (ι.j t) H := by
  obtain ⟨mw,sz⟩ := transfer_schedule ι k'
  obtain ⟨f',mf,e',all⟩ := Sparse.sequence v'.order mw ((v'.points _).mpr ⟨_,ht,it,rfl⟩)
  obtain ⟨F,j',s',u',d'⟩ := Sparse.chain v'.order mf (fun n h => (all n h).1)
  have hit (n) (hn : N.mem n N.omega) := (j' _).mpr ⟨n,hn,v'.order.1 _ (mf.2 _ hn).1⟩
  refine ⟨F,e' ▸ hit _ N.laws.infinity.1.1,s',u',d',?_⟩
  intro n hn
  refine ⟨_,hit _ (N.laws.infinity.1.2 _ hn),?_⟩
  apply (all n hn).2.resolve_right
  intro no
  obtain ⟨i,hi,rfl⟩ := (Reading.digit ι _).mp hn
  obtain ⟨X,hX,dec⟩ := k'.2.2.1 _ hi
  have hm := (mf.2 _ hn).1
  obtain ⟨p,hp,tp,p₀⟩ := (v'.points _).mp hm
  obtain ⟨q,eq,tq,dq⟩ := v₀.pick cp g hp tp hX
  have qm := (v'.points _).mpr ⟨q,(v₀.above.2.1 _ _ eq).1,tq,rfl⟩
  apply no (ι.j q) _ ((sz _ hi _).mpr ((dec _).mpr ⟨(v₀.above.2.1 _ _ eq).1,dq⟩))
  rw [←p₀] at hm ⊢
  exact (v'.edge _ _ qm hm).mpr eq

end IU13B1.Stretch
