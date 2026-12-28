import WeftRootFree
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}

theorem free_prefix (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (g : Generic (internalOrder s.it.orderOn) G)
    (h : p ∈ segment V G R₀) :
    ∃ B, Count V B ∧
      ∀ x y, V.mem x (C V) → ¬ V.mem x B → V.mem y (C V) →
      ∃ q v, V.mem q R₀ ∧ V.atPair L q p ∧ V.atPair q V.empty v ∧ rootLabel V Q₀ v x y := by
  obtain ⟨W⟩ := stock_exists (s.world g)
  obtain ⟨N,_,_,tab,_⟩ := m.evaluated g W
  have d : DenseOn (s.world g) N.carrier N.edges N.carrier := by
    refine ⟨refl _,?_⟩
    exact fun t b => ⟨t,b,(N.edge _ _).mpr (IU11121.Forcing.self ((N.valid _).mp b))⟩
  obtain ⟨t,k,_,l⟩ := s.find_slot g W tab h N d
  obtain ⟨B,r,b⟩ := free_slot s g W tab k
  refine ⟨B,r,?_⟩
  intro x y hx nx hy
  obtain ⟨v,v₀,a,u⟩ := b x y hx nx hy
  have link (z : V.obj) (i : V.atPair p V.empty z) :
      linked V D₀ V.empty (segment V G Q₀) v z := by
    have j := s.slot g h i
    apply (tab.compares _ _ v₀ j).mp
    exact (tripleOrder W).trans (tab.names _ v₀) (tab.names _ k) (tab.names _ j)
      u ((tab.compares _ _ k j).mpr (l _ i))
  obtain ⟨z,e⟩ := prefix_exists V p V.empty
  obtain ⟨q,_,q₀,t₀,_,_,_,o⟩ := s.supply g h e (s.restrict_mem g h e) v₀ link
  exact ⟨q,v,q₀,t₀,o,a⟩

theorem one_sub (o : V.Ordinal J) (n : V.mem V.empty J) : V.sub (V.succ V.empty) J := by
  intro i h
  exact ((V.mem_succ _ _).mp h).elim (fun b => o.1 _ n _ b) (fun b => b.symm ▸ n)

end IU13B2.Dyadic.InternalTree.Loom
