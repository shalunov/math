import IU13BStretchDecide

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

variable {B' L' : N.obj}

structure Fibre (ι : Inclusion M N) (C E π : M.obj) (G : Set M.obj) (B L : N.obj) : Prop where
  points : ∀ y, N.mem y B ↔ ∃ p, M.mem p C ∧ M.app π p ∈ G ∧ ι.j p = y
  order : Ordered N B L
  edge : ∀ p q, N.mem (ι.j p) B → N.mem (ι.j q) B →
    (N.atPair L (ι.j p) (ι.j q) ↔ M.atPair E p q)

include v₀ in
theorem Projection.quotient (a' : Visible ι I G) :
    ∃ B L, Fibre ι C E π G B L := by
  obtain ⟨B,m'⟩ := N.cut (ι.j C) (push (ι.j π) (N.env I))
    (fun t => ∃ x, N.atPair (t 1) (t 0) x ∧ N.mem x (t 2)) (by int16410)
  have k' (y) : N.mem y B ↔ ∃ p, M.mem p C ∧ M.app π p ∈ G ∧ ι.j p = y := by
    rw [m']
    constructor
    · rintro ⟨j',x,t',z'⟩
      obtain ⟨p,hp,rfl⟩ := (ι.members _ _).mp j'
      obtain ⟨q,hq,rfl⟩ := (a' _).mp z'
      exact ⟨_,hp,(map_at v₀.map ((ι.graph _ _ _).mp t')).symm ▸ hq,rfl⟩
    rintro ⟨p,hp,b',rfl⟩
    exact ⟨(ι.mem _ _).mpr hp,_,(ι.graph _ _ _).mpr (v₀.map.2 _ hp).2,(a' _).mpr ⟨_,b',rfl⟩⟩
  obtain ⟨L,rel⟩ := N.relate B B (N.env (ι.j E))
    (fun t => N.atPair (t 2) (t 0) (t 1)) (by int16410)
  change N.Rel B B L (N.atPair (ι.j E)) at rel
  have e (p q) (h : N.atPair L p q) : N.mem p B ∧ N.mem q B := by
    obtain ⟨_,_,j,t,a⟩ := rel.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := N) a
    exact ⟨j,t⟩
  refine ⟨B,L,k',⟨?_,e,?_⟩,fun _ _ i₁ i₂ => (rel.2 _ _ i₁ i₂).trans (ι.graph _ _ _)⟩
  · intro p hp
    obtain ⟨x,hx,_,rfl⟩ := (k' _).mp hp
    exact (rel.2 _ _ hp hp).mpr ((ι.graph _ _ _).mpr (v₀.above.1 _ hx))
  intro p q r a₁ a₂
  obtain ⟨i₁,i₂⟩ := e _ _ a₁
  have i₃ := (e _ _ a₂).2
  obtain ⟨_,_,_,rfl⟩ := (k' _).mp i₁
  obtain ⟨_,_,_,rfl⟩ := (k' _).mp i₂
  obtain ⟨_,_,_,rfl⟩ := (k' _).mp i₃
  exact (rel.2 _ _ i₁ i₃).mpr ((ι.graph _ _ _).mpr (v₀.above.2.2 _ _ _
    ((ι.graph _ _ _).mp ((rel.2 _ _ i₁ i₂).mp a₁)) ((ι.graph _ _ _).mp ((rel.2 _ _ i₂ i₃).mp a₂))))

end IU13B1.Stretch
