import CosetsNormal1636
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
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Cosets
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic

structure Data (V : ZFCModel.{0}) (X o : V.obj) (μ : V.obj → V.obj → V.obj)
    (ι : V.obj → V.obj) : Prop where
  df : Binary V μ
  unary : InternalFn V ι
  closed : OnSet V X μ
  neg : ∀ x, V.mem x X → V.mem (ι x) X
  unit : V.mem o X
  assoc : ∀ x y z, V.mem x X → V.mem y X → V.mem z X → μ (μ x y) z = μ x (μ y z)
  left : ∀ x, V.mem x X → μ o x = x
  inv : ∀ x, V.mem x X → μ (ι x) x = o

variable {μ : V.obj → V.obj → V.obj} {ι : V.obj → V.obj}

theorem Data.cancel (d : Data V X o μ ι) (a : V.mem x X) (b : V.mem y X) (c : V.mem z X)
    (h : μ x y = μ x z) : y = z := by
  have e := congrArg (μ (ι x)) h
  rw [←d.assoc _ _ _ (d.neg _ a) a b,←d.assoc _ _ _ (d.neg _ a) a c,d.inv _ a,
    d.left _ b,d.left _ c] at e
  exact e

theorem Data.right (d : Data V X o μ ι) (a : V.mem x X) : μ x o = x := by
  apply d.cancel (d.neg _ a) (d.closed a d.unit) a
  rw [←d.assoc _ _ _ (d.neg _ a) a d.unit,d.inv _ a,d.left _ d.unit]

theorem Data.inverse (d : Data V X o μ ι) (a : V.mem x X) : μ x (ι x) = o := by
  apply d.cancel (d.neg _ a) (d.closed a (d.neg _ a)) d.unit
  rw [←d.assoc _ _ _ (d.neg _ a) a (d.neg _ a),d.inv _ a,d.left _ (d.neg _ a),
    d.right (d.neg _ a)]

theorem Data.group (d : Data V X o μ ι) :
    ∃ G : GroupCode V, G.carrier = X ∧ G.id = o ∧
      (∀ x y, V.mem x X → V.mem y X → G.prod x y = μ x y) ∧
      ∀ x, V.mem x X → G.inverse x = ι x := by
  obtain ⟨M,m⟩ := Language.tabulate d.df d.closed
  obtain ⟨I,p,u⟩ := V.func X X ι (d.unary (DF.input _)) d.neg
  have v (x) (a : V.mem x X) : V.app I x = ι x := (ev_map p a).symm.trans (u _ a)
  have t : Conjugation.GroupOn V.toSets X M o I := by
    refine ⟨m.table,p,d.unit,?_,?_,?_⟩
    · intro x y z a b c
      rw [m.same a b,m.same b c,m.same (d.closed a b) c,m.same a (d.closed b c),d.assoc _ _ _ a b c]
    · intro x a
      rw [m.same d.unit a,m.same a d.unit]
      exact ⟨d.left _ a,d.right a⟩
    intro x a
    rw [v _ a,m.same (d.neg _ a) a,m.same a (d.neg _ a)]
    exact ⟨d.inv _ a,d.inverse a⟩
  exact ⟨Conjugation.group t,rfl,rfl,fun _ _ a b => m.same a b,v⟩
end Cosets
end Interval
end IU1636.Relative
