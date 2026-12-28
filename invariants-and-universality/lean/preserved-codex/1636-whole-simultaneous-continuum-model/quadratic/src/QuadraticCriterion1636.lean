import QuadraticPartition1636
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
variable (R' : Free P)
def Clear (U : V.obj) :=
  ∀ z, V.mem z U → ∀ i, V.mem i V.omega → V.ev z (R'.D.idx.lin i) = s.z
def Diagonal (Q : Space s) (U y : V.obj) :=
  ∀ z, V.mem z U → ∀ i, V.mem i V.omega → R'.wt i i z y Q = Q.O
def Pairs (Q : Space s) (U x y : V.obj) :=
  ∀ z, V.mem z U → ∀ i j, V.mem i V.omega → V.mem j V.omega →
    Q.plus (R'.wt i j z x Q) (R'.wt j i z y Q) = Q.O

variable {R'}
structure Tests (R' : Free P) (Q : Space s) (U : V.obj) (γ : V.obj → V.obj → V.obj) : Prop where
  diag : ∀ ⦃x⦄, V.mem x Q.X → R'.Diagonal Q U (γ x x)
  pair : ∀ ⦃x y⦄, V.mem x Q.X → V.mem y Q.X → R'.Pairs Q U (γ x y) (γ y x)

theorem tests (u : Alphabet V.toSets s.base L) (d : TripleFree Q γ)
    (t : Models Q L E γ) (p : ∀ z, V.mem z U ↔ R'.Relator L E z) : R'.Tests Q U γ :=
  ⟨fun _ a _ h _ i => diagonal u d t ((p _).mp h) a i,
    fun _ _ a b _ h _ _ i j => mixed u d t ((p _).mp h) a b i j⟩

theorem of_tests (u : Alphabet V.toSets s.base L) (d : TripleFree Q γ)
    (p : ∀ z, V.mem z U ↔ R'.Relator L E z) (k : R'.Clear U) (h : R'.Tests Q U γ) :
    Models Q L E γ := by
  obtain ⟨B,b⟩ := R'.partition
  apply of_zero R' u d
  intro z t v w r c
  have m := relator_mem t
  have e := (p _).mpr t
  apply blocks R'.D.basis c.lin m B
  intro i a y g
  rcases R'.D.idx.cases a with ⟨i,n,rfl⟩|⟨x,n,rfl⟩
  · rw [single_piece R'.D.basis m (R'.D.idx.first n) g (fun _ q => b.lone n q),
      k z e i n,P.zs (R'.D.basis.mem (R'.D.idx.first n)),c.lin.zero]
  obtain ⟨i,j,l,q,rfl⟩ := (cross_spec _ _ _ _).mp n
  have t := R'.slot_mem l q
  have f := R'.slot_mem q l
  by_cases s' : i = j
  · subst j
    rw [single_piece R'.D.basis m t g (fun _ u v => or_self_iff.mp ((b.products l l u).mp v)),
      c.lin.smul (typed R'.D.basis t m) (R'.D.basis.mem t)]
    change Q.scale _ (V.ev r (R'.D.val (V.ordered i i))) = _
    rw [c.terms l l]
    exact h.diag (ev_mem w l) z e i l
  have ne : R'.slot i j ≠ R'.slot j i := fun u => s' ((R'.slot_eq l q q l).mp u).1
  rw [pair_piece R'.D.basis m t f ne g (fun _ a => b.products l q a),
    c.lin.add (P.smul (typed R'.D.basis t m) (R'.D.basis.mem t))
      (P.smul (typed R'.D.basis f m) (R'.D.basis.mem f)),
    c.lin.smul (typed R'.D.basis t m) (R'.D.basis.mem t),
    c.lin.smul (typed R'.D.basis f m) (R'.D.basis.mem f)]
  change Q.plus (Q.scale _ (V.ev r (R'.D.val (V.ordered i j))))
    (Q.scale _ (V.ev r (R'.D.val (V.ordered j i)))) = _
  rw [c.terms l q,c.terms q l]
  exact h.pair (ev_mem w l) (ev_mem w q) _ e _ _ l q
end Free

end Quadratic
end Interval
end IU1636.Relative
