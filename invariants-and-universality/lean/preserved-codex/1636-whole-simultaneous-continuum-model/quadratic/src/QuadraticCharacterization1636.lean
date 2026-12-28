import QuadraticPolar1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}
variable {C' : Layout P X Y}
variable {R' : Free P}

namespace Free
def BasisTests (R' : Free P) (Q : Space s) (J f U : V.obj) (γ : V.obj → V.obj → V.obj) :=
  (∀ i, V.mem i J → R'.Diagonal Q U (γ (V.ev f i) (V.ev f i))) ∧
    ∀ i j, V.mem i J → V.mem j J →
      R'.Pairs Q U (γ (V.ev f i) (V.ev f j)) (γ (V.ev f j) (V.ev f i))

theorem tests_of_basis (m : Basis Q I J f) (d : Bilinear Q Q Q γ)
    (a : V.sub U P.X) (h : R'.BasisTests Q J f U γ) : R'.Tests Q U γ := by
  have eq (z) (t : V.mem z U) (i j) (k : V.mem i V.omega) (l : V.mem j V.omega) :
      ∀ ⦃x y⦄, V.mem x Q.X → V.mem y Q.X →
        Blend Q γ (V.ev z (R'.slot i j)) (V.ev z (R'.slot j i)) x y = Q.O :=
    blend_all m d (typed R'.D.basis (R'.slot_mem k l) (a _ t))
      (typed R'.D.basis (R'.slot_mem l k) (a _ t)) (fun _ _ u v => h.2 _ _ u v z t i j k l)
  refine ⟨?_,fun _ _ u v _ t _ _ k l => eq _ t _ _ k l u v⟩
  intro x u z t i k
  exact polar_all m d (typed R'.D.basis (R'.slot_mem k k) (a _ t))
    (fun _ n => h.1 _ n z t i k) (eq _ t _ _ k k) u

theorem criterion (m : Basis Q I J f) (u : Alphabet V.toSets s.base L) (d : TripleFree Q γ)
    (p : ∀ z, V.mem z U ↔ R'.Relator L E z) (v : ∃ x, V.mem x Q.X ∧ x ≠ Q.O) :
    Models Q L E γ ↔ R'.Clear U ∧ R'.BasisTests Q J f U γ := by
  constructor
  · intro e
    have r := tests u d e p
    exact ⟨fun _ a _ b => clear u d e ((p _).mp a) b v,fun _ a => r.diag (m.mem a),
      fun _ _ a b => r.pair (m.mem a) (m.mem b)⟩
  exact fun h => of_tests u d p h.1
    (tests_of_basis m d.toBilinear (fun _ a => relator_mem ((p _).mp a)) h.2)

theorem trivial (v : ¬ ∃ x, V.mem x Q.X ∧ x ≠ Q.O) :
    Models Q L E γ := by
  have t (x) (h : V.mem x Q.X) : x = Q.O := Classical.byContradiction (fun e => v ⟨x,h,e⟩)
  intro _ _ _ _ _ _ i j _ _ _ m
  exact (t _ (ev_mem m.1 i)).trans (t _ (ev_mem m.1 j)).symm
end Free

end Quadratic
end Interval
end IU1636.Relative
