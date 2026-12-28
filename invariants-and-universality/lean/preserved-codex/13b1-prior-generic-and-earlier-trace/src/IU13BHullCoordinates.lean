import IU13BSparseInterface

namespace IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short

open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}


structure Spine (V : ZFCModel.{0}) (A a d W t f : V.obj) : Prop where
  coords : ∀ x, V.mem x W ↔ V.mem x A ∧ V.mem x d ∧ ¬V.mem x a
  positive : V.mem V.empty t
  short : V.mem t V.omegaOne
  onto : V.Map f W t ∧ V.Onto f W t
  inj : V.InjOn f W
  order : ∀ x y, V.mem x W → V.mem y W → (V.mem (V.app f x) (V.app f y) ↔ V.mem x y)
  first : V.app f a = V.empty

theorem compress (o : V.Ordinal d) (sub : V.sub W d) (c : Count V W) :
    ∃ t f, V.mem t V.omegaOne ∧ (V.Map f W t ∧ V.Onto f W t) ∧
      V.InjOn f W ∧ ∀ x y, V.mem x W → V.mem y W →
        (V.mem (V.app f x) (V.app f y) ↔ V.mem x y) := by
  obtain ⟨B,t,f,m⟩ := Fragment.graph V W
  have e := m.total
  subst B
  have inj : V.InjOn f W := m.injective (by
    intro x y b h i
    rcases o.2.2 _ _ (sub _ b) (sub _ h) with r|r|r
    · exact r
    · exact (not_self V _ ((i _ b).mpr r)).elim
    exact (not_self V _ ((i _ h).mp r)).elim)
  have r (x y) (u : V.mem x W) (v : V.mem y W) :
      V.mem (V.app f x) (V.app f y) ↔ V.mem x y := by
    rw [m.image v]
    constructor
    · rintro ⟨i,b,h,j⟩
      exact inj _ _ b u j ▸ h
    exact fun h => ⟨_,u,h,rfl⟩
  have tr : V.isTrans t := by
    intro y h x i
    obtain ⟨z,b,rfl⟩ := m.maps.2 _ h
    obtain ⟨j,u,_,rfl⟩ := (m.image b).mp i
    exact (m.maps.1.2 j u).1
  have ot : V.Ordinal t := by
    refine ⟨tr,?_,?_⟩
    · intro y h x i z j
      obtain ⟨l,b,rfl⟩ := m.maps.2 _ h
      obtain ⟨k,u,hk,rfl⟩ := (m.image b).mp i
      obtain ⟨n,v,hn,rfl⟩ := (m.image u).mp j
      exact (r _ _ v b).mpr (o.2.1 _ (sub _ b) _ hk _ hn)
    intro x y h i
    obtain ⟨k,u,rfl⟩ := m.maps.2 _ h
    obtain ⟨j,v,rfl⟩ := m.maps.2 _ i
    rw [r _ _ u v,r _ _ v u]
    exact (o.2.2 _ _ (sub _ u) (sub _ v)).imp_left (congrArg (V.app f))
  refine ⟨t,f,?_,m.maps,inj,r⟩
  rcases ord_compare ot V.laws.omegaOne_spec.1.1 with h|h
  · exact (Rank.uncountable V (ZFCModel.trans (sub_bound h)
      (ZFCModel.trans (sym_bound ⟨_,m.maps.1,inj,m.maps.2⟩) c))).elim
  exact h

end IU13B1.Hulls
