import IU13BNativeFreezeActualTwo
import IU13BNativeRetainedOrdinalBound

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Construction
open IU13B2.Dyadic.InternalTree.Rise IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Skipped IU11121.Forcing IU11121.Extension

namespace IU13B1.NativeProjection

structure FrozenGameProgram (M : ZFCModel.{0}) where
  π : M.obj
  i : M.obj
  A : M.obj
  I : M.obj
  v : M.obj
  B : M.obj
  D : M.obj
  L : M.obj
  K : M.obj
  x : M.obj
  tree : M.obj

def FrozenGameProgram.eval {M : ZFCModel.{0}} (P : FrozenGameProgram M) :
    M.obj → M.obj → Prop := FrozenGame M P.π P.i P.A P.I P.v P.B P.D P.L P.K P.x

def FrozenGameProgram.image {M E : ZFCModel.{0}} (P : FrozenGameProgram M)
    (e : Inclusion M E) : FrozenGameProgram E :=
  ⟨e.j P.π,e.j P.i,e.j P.A,e.j P.I,e.j P.v,e.j P.B,e.j P.D,e.j P.L,e.j P.K,e.j P.x,e.j P.tree⟩

def FrozenGameProgram.projects {M : ZFCModel.{0}} (P : FrozenGameProgram M) (κ : M.obj) :
    M.obj → M.obj → Prop := GameTreeProjects M P.π κ P.tree

def FrozenGameProgram.stable {M : ZFCModel.{0}} (P : FrozenGameProgram M) (κ : M.obj) :=
  ∀ (E : ZFCModel.{0}) (e : Inclusion M E), E.sub E.omegaOne (e.j κ) →
    ∀ l r, (P.image e).eval l r ↔ (P.image e).projects (e.j κ) l r

theorem freeze_actual_payoff {M : ZFCModel.{0}} {π κ : M.obj} {R : M.obj → M.obj → Prop}
    (gm : Grid M π) (r : Two M R) (cap : M.sub M.omegaOne κ) :
    ∃ P : FrozenGameProgram M, P.stable κ ∧
      ∀ l p, real M l → real M p → (P.projects κ l p ↔ R l p) := by
  obtain ⟨A,I,v,B,D,L,K,x,T,g,e⟩ := frozen_game_tree_of_two gm r cap
  exact ⟨⟨π,M.succ M.two,A,I,v,B,D,L,K,x,T⟩,e,fun l p hl hp => (g _ _ hl hp).symm⟩

def FrozenGamePair {M : ZFCModel.{0}} (κ R : M.obj) (P N : FrozenGameProgram M) :=
  P.stable κ ∧ N.stable κ ∧
    (∀ l r, real M l → real M r →
      (P.projects κ l r ↔ M.atPair R l r) ∧ (N.projects κ l r ↔ ¬M.atPair R l r))

theorem freeze_binary_pair {M : ZFCModel.{0}} {R κ : M.obj}
    (p : Two M (M.atPair R)) (n : Two M (fun l r => ¬M.atPair R l r))
    (cap : M.sub M.omegaOne κ) :
    ∃ P N, FrozenGamePair κ R P N := by
  obtain ⟨_,g⟩ := Cross.grid_exists M
  obtain ⟨P,ps,pg⟩ := freeze_actual_payoff g p cap
  obtain ⟨N,ns,ng⟩ := freeze_actual_payoff g n cap
  exact ⟨P,N,ps,ns,fun l r hl hr => ⟨pg _ _ hl hr,ng _ _ hl hr⟩⟩

/-- Each of the two actual original binary Wadge games has its own pair
of frozen, genuinely represented Σ² predicates. On the original model
they are exact logical complements; in receiving models the named
representations still read the frozen formulas. Exhaustiveness there
is a separate Σ³ absoluteness claim. -/
theorem actual_frozen_binary_pairs {V : ZFCModel.{0}} {P L T D : V.obj} {φ ψ : Formula}
    {G : Set V.obj} (sys : System V P L T D φ ψ)
    (N : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {δ κ : (extension N g).obj} (b : IU13B1.Sparse.NativeBinaryObstruction sys N g δ κ)
    (below : (extension N g).mem (extension N g).omegaTwo δ)
    (dκ : (extension N g).mem δ κ) (large : IU13B1.Large.Measurable (extension N g) κ) :
    let E := extension N g
    ∃ R S, ∃ P N P' N' : FrozenGameProgram E,
      FrozenGamePair κ R P N ∧ FrozenGamePair κ S P' N' ∧ (¬won E R ∨ ¬won E S) := by
  obtain ⟨R,S,r₁,r₂,s₁,s₂,no⟩ := IU13B1.Sparse.actual_binary_obstruction_classes sys N g b
  have cap := retained_ordinal_alphabet below dκ large
  obtain ⟨P,N,rr⟩ := freeze_binary_pair r₁ r₂ cap
  obtain ⟨P',N',ss⟩ := freeze_binary_pair s₁ s₂ cap
  exact ⟨R,S,P,N,P',N',rr,ss,no⟩

end IU13B1.NativeProjection
