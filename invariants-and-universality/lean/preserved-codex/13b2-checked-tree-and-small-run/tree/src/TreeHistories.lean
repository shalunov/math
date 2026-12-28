import TreeOneStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

def History (V : ZFCModel.{0}) (T E n f : V.obj) :=
  V.mem n V.omega ∧ V.Map f (V.succ n) T ∧
    ∀ i, V.mem i n → V.atPair E (V.app f i) (V.app f (V.succ i))

def Paths (V : ZFCModel.{0}) (o T E z : V.obj) :=
  ∃ n f m, z = V.ordered n f ∧ V.mem n o ∧ m = V.succ n ∧ V.Map f m T ∧
    ∀ i j x y, V.mem i n → j = V.succ i → V.atPair f i x → V.atPair f j y → V.atPair E x y

def Append (V : ZFCModel.{0}) (z r : V.obj) :=
  ∃ n f m g, z = V.ordered n f ∧ r = V.ordered m g ∧ m = V.succ n ∧ V.sub f g

def Tip (V : ZFCModel.{0}) (z x : V.obj) :=
  ∃ n f, z = V.ordered n f ∧ V.atPair f n x

structure Trie (V : ZFCModel.{0}) (T E Y L : V.obj) : Prop where
  nodes : ∀ z, V.mem z Y ↔ ∃ n f, z = V.ordered n f ∧ History V T E n f
  edges : V.Rel Y Y L (Append V)

theorem dPaths (V : ZFCModel.{0}) (o T E z : Nat) :
    V.D (fun s => Paths V (s o) (s T) (s E) (s z)) := by
  unfold Paths
  repeat first | apply D.graph | apply D.every | apply D.some | apply D.imp | apply D.both
               | apply D.succEq | apply D.atom | apply D.atPair | apply D.orderedEq

theorem dAppend (V : ZFCModel.{0}) (x y : Nat) :
    V.D (fun s => Append V (s x) (s y)) := by
  unfold Append
  repeat first | apply D.some | apply D.both | apply D.succEq | apply D.sub | apply D.orderedEq

theorem end_mem (V : ZFCModel.{0}) (n : V.obj) : V.mem n (V.succ n) :=
  (V.mem_succ _ _).mpr (.inr rfl)

theorem inc_mem (h : V.mem i n) : V.mem i (V.succ n) := (V.mem_succ _ _).mpr (.inl h)

theorem earlier (h : V.mem n V.omega) (i₀ : V.mem i n) :
    V.mem (V.succ i) (V.succ n) := by
  rcases V.omega_ord.2.2 _ _ (V.laws.infinity.1.2 _ (small h _ i₀)) h with k|k|k
  · exact (V.mem_succ _ _).mpr (.inr k)
  · exact inc_mem k
  exact (not_self (join h i₀ n k)).elim

theorem paths_iff :
    Paths V V.omega T E z ↔ ∃ n f, z = V.ordered n f ∧ History V T E n f := by
  constructor
  · rintro ⟨_,_,_,rfl,n,rfl,g,p⟩
    exact ⟨_,_,rfl,n,g,fun _ i => p _ _ _ _ i rfl (g.2 _ (inc_mem i)).2
      (g.2 _ (earlier n i)).2⟩
  rintro ⟨_,_,rfl,n,g,p⟩
  refine ⟨_,_,_,rfl,n,rfl,g,?_⟩
  rintro i _ _ _ x rfl d e
  rw [← map_at g d,← map_at g e]
  exact p _ x

theorem path_iff (t : Trie V T E Y L) :
    V.mem (V.ordered n f) Y ↔ History V T E n f := by
  rw [t.nodes]
  constructor
  · rintro ⟨_,_,e,h⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact h
  exact fun h => ⟨_,_,rfl,h⟩

end IU13B2.Dyadic.InternalTree
