import IU13BSparseSample

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}

open Cross InternalTree InternalTree.Reading InternalTree.SyntaxAll
variable (L : Presentation P) {yes : Bool} {θ : Formula}

variable {O : IU11121.Forcing.Order M.toSets} (B₀ : Presentation O)
  {Z : Set M.obj}

variable {L B₀}

theorem Samples.avoid (s : Samples L B₀ R) (g : Generic O Z)
    (i : p ∈ Pull M L.carrier R Z) (j : q ∈ Pull M L.carrier R Z)
    (n : ¬∃ v, M.mem v D ∧ v ∈ Pull M L.carrier R Z) :
    ∃ Y, Generic P (Pull M L.carrier R Y) ∧
      p ∈ Pull M L.carrier R Y ∧ q ∈ Pull M L.carrier R Y ∧
      ¬∃ v, M.mem v D ∧ v ∈ Pull M L.carrier R Y := by
  obtain ⟨r,h,k⟩ := absent B₀ g n
  obtain ⟨a,c,b,u⟩ := i
  obtain ⟨d,f,e,l⟩ := j
  obtain ⟨x,m,v,w⟩ := g.directed c b f e
  obtain ⟨y,t,yx,yr⟩ := g.directed x m r h
  obtain ⟨Y,z,y₀,pull⟩ := s _ ((B₀.valid _).mpr (g.valid _ t))
  exact ⟨Y,pull,⟨a,_,z.weaker _ y₀ _ (yx.trans v),u⟩,
    ⟨d,_,z.weaker _ y₀ _ (yx.trans w),l⟩,k z (z.weaker _ y₀ _ yr)⟩

theorem Samples.hit (s : Samples L B₀ R) (g : Generic O Z)
    (d : DenseOn M L.carrier L.edges D) :
    ∃ p, M.mem p D ∧ p ∈ Pull M L.carrier R Z := by
  by_contra n
  obtain ⟨r,h,k⟩ := absent B₀ g n
  obtain ⟨Y,z,y₀,pull⟩ := s _ ((B₀.valid _).mpr (g.valid _ h))
  exact k z y₀ ((to_meets L pull).meets D d)

theorem Samples.transfer (s : Samples L B₀ R) (g : Generic O Z) :
    Generic P (Pull M L.carrier R Z) := by
  apply meets_generic L
  refine ⟨fun _ i => i.1,?_,?_,?_,fun _ d => s.hit g d⟩
  · obtain ⟨p,_,h⟩ := s.hit g (D := L.carrier)
      ⟨fun _ a => a,fun _ a => ⟨_,a,(graph_order L).refl _ a⟩⟩
    exact ⟨p,h⟩
  · intro p q i j e
    by_contra n
    have a : ¬∃ v, M.mem v (M.pair q q) ∧ v ∈ Pull M L.carrier R Z := by
      rintro ⟨v,u,t⟩
      exact n (((M.laws.pair_spec _ _ _).mp u).elim (fun y => y ▸ t) (fun y => y ▸ t))
    obtain ⟨Y,z,b,_,k⟩ := s.avoid g i i a
    exact k ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),(to_meets L z).weak _ _ b j e⟩
  intro p q i j
  obtain ⟨D,h⟩ := M.cut L.carrier (push L.edges (push p (M.env q)))
    (fun a => M.atPair (a 1) (a 0) (a 2) ∧ M.atPair (a 1) (a 0) (a 3)) (by int16410)
  by_contra n
  have a : ¬∃ v, M.mem v D ∧ v ∈ Pull M L.carrier R Z := by
    rintro ⟨v,b,t⟩
    exact n ⟨v,t,((h v).mp b).2⟩
  obtain ⟨Y,z,b,c,k⟩ := s.avoid g i j a
  obtain ⟨r,t,u,v⟩ := (to_meets L z).directed _ _ b c
  exact k ⟨r,(h r).mpr ⟨t.1,u,v⟩,t⟩

end IU13B1.Sparse
