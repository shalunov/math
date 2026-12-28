import IU13BSparseTables

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B.ModelBT.Wadge IU16410.ZFCModel.Bank13B2
variable {κ δ μ V I L J Z g : M.obj}

/-- A whole internally indexed family of candidate strategies is met by one
    counterplay on a measure-one set of indices. All data are in M. -/
def Responses (M : ZFCModel.{0}) (κ μ F d k r s : M.obj) :=
  (∀ f T, M.Map f κ T → (∀ i, M.mem i κ → token M M.omega (M.app f i) False) →
    ∃ X x e u v, M.mem X μ ∧ real M x ∧ real M e ∧ real M u ∧ real M v ∧ M.sub u e ∧
      M.sub v e ∧ Play M F d k r s x e u v ∧
      ∀ i, M.mem i X → againstI M (M.app f i) x e u v) ∧
  ∀ f T g L h J, M.Map f κ T → M.Map g κ L → M.Map h κ J →
    (∀ i, M.mem i κ → token M M.omega (M.app f i) True ∧
      M.sub (M.app g i) (M.app f i) ∧ M.sub (M.app h i) (M.app f i)) →
    ∃ X x e u v, M.mem X μ ∧ real M x ∧ real M e ∧ real M u ∧ real M v ∧
      (Stops M e ∨ Play M F d k s r x e u v) ∧
      ∀ i, M.mem i X → againstII M (M.app f i) (M.app g i) (M.app h i) x e u v

theorem simultaneous (a : Ultra M κ μ) (o : M.mem M.omega κ)
    (b : Counterplays M F d k r s) : Responses M κ μ F d k r s := by
  constructor
  · intro f T mf legal
    obtain ⟨X,c,hx,i,hi,agree⟩ := tables a o mf mf mf
      (fun i hi => ⟨legal i hi,fun _ h => h,fun _ h => h⟩)
    obtain ⟨x,e,u,v,l,m,n,t,p,q,w,z⟩ := b.1 _ (legal i (hx i hi))
    refine ⟨_,_,_,_,_,c,l,m,n,t,p,q,z,?_⟩
    intro j hj
    rwa [← (agree j hj).1]
  intro f T g L h J mf mg mh legal
  obtain ⟨X,c,hx,i,hi,agree⟩ := tables a o mf mg mh legal
  obtain ⟨hf,hg,hh⟩ := legal i (hx i hi)
  obtain ⟨x,e,u,v,l,m,n,t,w,z⟩ := b.2 _ _ _ hf hg hh
  refine ⟨_,_,_,_,_,c,l,m,n,t,z,?_⟩
  intro j hj
  obtain ⟨rf,rg,rh⟩ := agree j hj
  rwa [← rf,← rg,← rh]

end IU13B1.Sparse
