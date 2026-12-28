import IU13BTraceShorten

namespace IU13B1.TraceName
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (childBound)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2500000

open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Reading
open IU13B2.Dyadic.InternalTree.Rise IU13B2.Dyadic.InternalTree.Construction
open IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge.Projective.Short
variable {π τ Z Q : M.obj} {φ ψ : Formula}

open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Rank
open IU13B2.Dyadic.FirstTrace IU13B2.Dyadic.StemCode IU13B2.Dyadic.Fragment
variable {J L₀ R₀ P₀ : M.obj}

def Viable (M : ZFCModel.{0}) (S a : M.obj) (G : Set M.obj) (p : M.obj) :=
  M.mem p S ∧ ∃ q ∈ G, Bank13B2.Prefix M p a q

/-- Meet one arbitrary ground dense set while keeping the prescribed
generic at the same cut. The deciding set is constructed in M. -/
theorem quotient_dense (it : Iteration M S L₀ T D) (i : M.mem a M.omegaTwo)
    (c : Cut M S a Q) (u : Generic (internalOrder (cut_order it.orderOn c)) G)
    (vp : Viable M S a G p) (d : DenseOn M S L₀ X) :
    ∃ t, Viable M S a G t ∧ M.atPair L₀ t p ∧ M.mem t X := by
  obtain ⟨m,q,h,r⟩ := vp
  obtain ⟨Y,b⟩ := M.cut Q (push X (push L₀ (push p (M.env a))))
    (fun s => ∃ t, M.mem t (s 1) ∧ M.atPair (s 2) t (s 3) ∧ Bank13B2.Prefix M t (s 4) (s 0))
    (by unfold Bank13B2.Prefix; int16410)
  change ∀ y, M.mem y Y ↔ M.mem y Q ∧
    ∃ t, M.mem t X ∧ M.atPair L₀ t p ∧ Bank13B2.Prefix M t a y at b
  obtain ⟨x,v,hx|miss⟩ := u.ground Y
  · obtain ⟨_,t,e,f,k⟩ := (b _).mp hx
    exact ⟨t,⟨d.1 _ e,x,v,k⟩,f,e⟩
  obtain ⟨y,l,ex,eq⟩ := u.directed x v q h
  obtain ⟨e,k⟩ := (c _).mp (u.valid _ l)
  obtain ⟨z,z₀,sp,sy⟩ := (it.projections.restrict _ i _ _ m r).2.2.2 y e k eq.2.2
  obtain ⟨t,g,zt⟩ := d.2 _ z₀
  obtain ⟨s,j⟩ := prefix_exists M t a
  have t₀ := d.1 _ g
  have o := it.orderOn
  obtain ⟨s₀,_,b',_⟩ := it.projections.restrict _ i _ _ t₀ j
  have s₁ := (c _).mpr ⟨s₀,prefix_early j⟩
  have ys := b' _ e k (o.transitive _ _ _ t₀ z₀ e zt sy)
  exact (miss s ((show Refines (internalOrder (cut_order it.orderOn c)) s y from
    ⟨s₁,u.valid _ l,ys⟩).trans ex)
    ((b s).mpr ⟨s₁,t,g,o.transitive _ _ _ t₀ z₀ m zt sp,j⟩)).elim

end IU13B1.TraceName
