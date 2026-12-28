import StitchTheory1636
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
namespace Stitch
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic
open Cosets
open scoped commutatorElement
variable {R' S' F' L' P' : Point G → Point H → Prop} {u' v' w' : Point H}

namespace Rings
open SortKind
open Expansion
variable (s : Cosets.Layer G)

theorem times (x y : Point G) : ring.op s V.one x.v y.v = (x*y).v := by
  rw [at_point,term,ite_eq_right (two_tags V).2.2.symm,ite_eq_left rfl]

theorem bracket (x y : Point G) : ring.op s V.empty x.v y.v = (s.br x y).v := by
  rw [at_point,term,ite_eq_left rfl]
theorem minus (x y : Point G) : ring.op s V.two x.v y.v = (x⁻¹).v := by
  have e : V.two ≠ V.one := fun h => IU16410.not_self V V.one (h ▸ (two_tags V).2.1)
  rw [at_point,term,ite_eq_right (nonempty_set (two_tags V).1),ite_eq_right e]

theorem all (x : V.obj) (a : V.mem x G.carrier) : ∃ z : Point G, x=z.v := ⟨⟨_,a⟩,rfl⟩

theorem laws (a : ring.Legal s) (A B e : V.obj) :
    Laws V.toSets V.empty A B e G.carrier G.id (ring.op s) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,fun _ _ _ m => (V.laws.empty_spec _ m).elim,
    fun _ m => (V.laws.empty_spec _ m).elim,fun _ _ _ m => (V.laws.empty_spec _ m).elim,
    fun _ _ _ m => (V.laws.empty_spec _ m).elim,fun _ _ _ m => (V.laws.empty_spec _ m).elim,
    fun _ _ _ m => (V.laws.empty_spec _ m).elim,fun _ _ _ m => (V.laws.empty_spec _ m).elim⟩
  · intro x y z p q r
    obtain ⟨x,rfl⟩ := all _ p
    obtain ⟨y,rfl⟩ := all _ q
    obtain ⟨z,rfl⟩ := all _ r
    rw [times,times,times,times,mul_assoc]
  · intro x y p q
    obtain ⟨x,rfl⟩ := all _ p
    obtain ⟨y,rfl⟩ := all _ q
    rw [times,times,a x y]
  · intro x p
    obtain ⟨x,rfl⟩ := all _ p
    exact (times s x 1).trans (congrArg Point.v (mul_one x))
  · intro x y p q
    obtain ⟨x,rfl⟩ := all _ p
    obtain ⟨y,rfl⟩ := all _ q
    rw [minus,minus]
  · intro x p
    obtain ⟨x,rfl⟩ := all _ p
    rw [minus,times,mul_inv_cancel]
    rfl
  · intro x y z p q r
    obtain ⟨x,rfl⟩ := all _ p
    obtain ⟨y,rfl⟩ := all _ q
    obtain ⟨z,rfl⟩ := all _ r
    simp only [times,bracket,s.right]
  · intro x y z p q r
    obtain ⟨x,rfl⟩ := all _ p
    obtain ⟨y,rfl⟩ := all _ q
    obtain ⟨z,rfl⟩ := all _ r
    simp only [times,bracket,s.left]
  intro x y z p q r
  obtain ⟨x,rfl⟩ := all _ p
  obtain ⟨y,rfl⟩ := all _ q
  obtain ⟨z,rfl⟩ := all _ r
  simp only [bracket,(s.kill _ (s.range x y) z).1,(s.kill _ (s.range y z) x).2]

theorem present (a : Alphabet V.toSets V.empty L) (b : ring.Legal s) (h : ring.Models s L E)
    (A B e : V.obj) :
    ∃ H M, Expansion.Fits V.toSets V.empty A B e L E G.carrier G.id H M ∧
      DisplaysOps V L G.carrier H (ring.op s) := by
  obtain ⟨Y,y⟩ := make_chart (ring.ternary s) (ring.closed s L)
  obtain ⟨N,n⟩ := Language.tabulate (Expansion.binary (ring.ternary s) V.empty)
    (ring.closed s L _ (symbol_mul a))
  have r := compare (μ:=ring.op s) a G.unit_mem (run_closed y.chart) y.atSlot
  exact ⟨Y,N,⟨y.chart,n.table,G.unit_mem,fun _ _ u v => (n.same u v).trans
    (y.atSlot (symbol_mul a) u v).symm,reflect r (.inl rfl) (laws s b A B e),
    (Language.equations (fun _ l _ _ u v => y.atSlot l u v)).mpr h⟩,y⟩
end Rings
end Stitch
end Interval
end IU1636.Relative
