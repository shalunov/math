import LabelledUniversal1636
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
namespace Labelled
open Quadratic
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
variable {lie : Bool} {G': Space s}
variable {D' : Layout Q (Tags V) V.omegaTwo}

structure Natural (s : Scalars V) (L E X o : V.obj) (μ : V.obj → V.obj → V.obj → V.obj) : Prop where
  alphabet : Alphabet V.toSets s.base L
  df : Equations.Ternary V μ
  closed : Equations.Closed V L X μ
  mem : V.mem o X
  eqs : Equations.Satisfies V L E X o μ
  assoc : ∀ x y z, V.mem x X → V.mem y X → V.mem z X →
    μ V.one (μ V.one x y) z = μ V.one x (μ V.one y z)
  comm : ∀ x y, V.mem x X → V.mem y X → μ V.one x y = μ V.one y x
  right : ∀ x, V.mem x X → μ V.one x o = x
  first : ∀ x y, V.mem x X → V.mem y X → μ V.two x y = μ V.two x x
  neg : ∀ x, V.mem x X → μ V.one x (μ V.two x x) = o
  addR : ∀ x y z, V.mem x X → V.mem y X → V.mem z X →
    μ V.empty x (μ V.one y z) = μ V.one (μ V.empty x y) (μ V.empty x z)
  addL : ∀ x y z, V.mem x X → V.mem y X → V.mem z X →
    μ V.empty (μ V.one x y) z = μ V.one (μ V.empty x z) (μ V.empty y z)
  linear : Derivation.Linear V.toSets s.base s.A s.B s.e X μ
  xyz : ∀ x y z, V.mem x X → V.mem y X → V.mem z X → μ V.empty (μ V.empty x y) z = o
  zxy : ∀ x y z, V.mem x X → V.mem y X → V.mem z X → μ V.empty z (μ V.empty x y) = o

namespace Natural
variable (h : Natural s L E X o μ)
def space (h : Natural s L E X o μ) : Space s where
  X := X
  O := o
  plus := μ V.one
  scale := fun k x => μ (V.ordered V.empty k) x x
  dp := binary h.df _
  ds := fun a b => h.df ((DF.const _ _).ordered a) b b
  zero := h.mem
  add := h.closed _ ((h.alphabet _).mpr (.inr (.inl rfl)))
  smul := fun _ _ a b => h.closed _ ((h.alphabet _).mpr (.inr (.inr (.inr ⟨_,a,rfl⟩)))) b b
  assoc := fun _ _ _ => h.assoc _ _ _
  comm := fun _ _ => h.comm _ _
  right := fun _ => h.right _
  inv := fun _ b => ⟨_,h.closed _ ((h.alphabet _).mpr (.inr (.inr (.inl rfl)))) b b,h.neg _ b⟩
  unit := fun _ => h.linear.2.1 _
  prod := fun _ _ _ a b c => (h.linear.2.2.1 _ _ _ a b c).1
  sum := fun _ _ _ a b c => (h.linear.2.2.1 _ _ _ a b c).2
  dist := fun _ _ _ a b c => (h.linear.2.2.2 _ _ _ a b c).1

theorem same (l) (k : V.mem l L) (x y) (a : V.mem x X) (b : V.mem y X) :
    μ l x y = command h.space (μ V.empty) l x y := by
  rcases (h.alphabet _).mp k with rfl|rfl|rfl|⟨i,m,rfl⟩
  · exact (cmd0 _ _ _ _).symm
  · exact (cmd1 h.space (μ V.empty) x y).symm
  · rw [cmd2,h.first _ _ a b]
    exact h.space.cancel a (h.closed _ ((h.alphabet _).mpr (.inr (.inr (.inl rfl)))) a a)
      (h.space.smul (minus_mem s) a) ((h.neg _ a).trans (minus_eq h.space a).symm)
  rw [cmd_s]
  exact h.linear.1 _ _ _ m a b

theorem nil : TripleFree h.space (μ V.empty) := by
  have w := h.closed _ (symbol_mul h.alphabet)
  refine ⟨⟨binary h.df _,?_,?_⟩,fun _ _ _ => h.xyz _ _ _,fun _ _ _ => h.zxy _ _ _⟩
  · intro y b
    refine ⟨fun x => h.df (DF.const _ _) x (DF.const _ _),fun _ a => w a b,?_,
      fun _ _ a c => h.addL _ _ _ a c b,fun _ _ m a => (h.linear.2.2.2 _ _ _ m a b).2.1⟩
    have e := h.addL o o y h.mem h.mem b
    rw [h.right _ h.mem] at e
    exact h.space.cancel (w h.mem b) (w h.mem b) h.mem
      (e.symm.trans (h.right _ (w h.mem b)).symm)
  intro x a
  refine ⟨fun y => h.df (DF.const _ _) (DF.const _ _) y,fun _ b => w a b,?_,
    fun _ _ b c => h.addR _ _ _ a b c,fun _ _ m b => (h.linear.2.2.2 _ _ _ m a b).2.2⟩
  have e := h.addR x o o a h.mem h.mem
  rw [h.right _ h.mem] at e
  exact h.space.cancel (w a h.mem) (w a h.mem) h.mem
    (e.symm.trans (h.right _ (w a h.mem)).symm)

theorem legal (alt : lie = true → ∀ x, V.mem x X → μ V.empty x x = o) :
    Legal h.space L E lie (μ V.empty) := by
  refine ⟨h.nil,fun e _ => alt e _,(equations h.same).mp ?_⟩
  exact (equations (μ:=μ) (ν:=μ) (fun _ _ _ _ _ _ => rfl)).mpr h.eqs
end Natural

end Labelled
end Interval
end IU1636.Relative
