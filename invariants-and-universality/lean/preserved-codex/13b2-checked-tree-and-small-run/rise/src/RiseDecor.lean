import RiseUnchanged
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}

/-- A marker is never an ordered pair. It has no effect on name evaluation. -/
def Decor (V : ZFCModel.{0}) (e v S w : V.obj) :=
  ∀ t, V.mem t w ↔ (V.mem t v ∧ ∃ x y, t = V.ordered x y) ∨
    (∀ z, V.mem z t ↔ z = e ∨ z = S)

theorem unmarked (V : ZFCModel.{0}) (x y : V.obj) : ¬ V.mem V.empty (V.ordered x y) := by
  intro h
  rcases (V.laws.pair_spec _ _ _).mp h with e|e
  · have k : V.mem x (V.singleton x) := (V.laws.pair_spec _ _ _).mpr (.inl rfl)
    rw [← e] at k
    exact V.laws.empty_spec _ k
  have k : V.mem x (V.pair x y) := (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  rw [← e] at k
  exact V.laws.empty_spec _ k

theorem decor_pairs (h : Decor V V.empty v S w) : V.atPair w x y ↔ V.atPair v x y :=
  ⟨fun i => (((h _).mp i).resolve_right (fun s =>
    unmarked V _ _ ((s _).mpr (.inl rfl)))).1,fun i => (h _).mpr (.inl ⟨i,_,_,rfl⟩)⟩

theorem marked_value (M : Presentation O) (g : Generic O G)
    (h : Decor V V.empty v S w) : g.name w = g.name v := by
  apply (extension M g).laws.ext
  intro z
  refine (g.members z w).trans (Iff.trans ?_ (g.members z v).symm)
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr (decor_pairs h) Iff.rfl)

theorem decorate (m : Universe V k χ H) (v₀ : V.mem v H) (s : V.mem S H) :
    ∃ w, V.mem w H ∧ Decor V V.empty v S w := by
  obtain ⟨Z,r⟩ := V.cut v (V.env S)
    (fun l => ∃ x y, l 0 = V.ordered x y) (by int16410)
  have e : V.mem V.empty H := m.subset s (fun _ i => (V.laws.empty_spec _ i).elim)
  have j := m.pair e s
  have z := m.subset v₀ (Y := Z) (fun _ i => ((r _).mp i).1)
  refine ⟨V.adjoin Z (V.pair V.empty S),small_union m (m.pair z (m.pair j j)),?_⟩
  intro t
  rw [V.adjoin_iff,r]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro rfl
    exact fun _ => V.laws.pair_spec _ _ _
  exact fun b => V.laws.ext _ _ (fun _ => (b _).trans (V.laws.pair_spec _ _ _).symm)

def Decode (V : ZFCModel.{0}) (e p d : V.obj) :=
  ∀ x v, V.atPair p x v ↔ ∃ y t m, V.atPair d x y ∧ V.mem m y ∧ V.mem e m ∧ V.mem t m ∧ V.mem v t

def Embedded (V : ZFCModel.{0}) (P E e : V.obj) :=
  ∀ J, DenseOn V P E J → (∀ x y, V.mem x J → V.atPair E y x → V.mem y J) →
    ∀ p, V.mem p P → ∃ d, V.mem d J ∧ Decode V e p d

end IU13B2.Dyadic.InternalTree.Rise
