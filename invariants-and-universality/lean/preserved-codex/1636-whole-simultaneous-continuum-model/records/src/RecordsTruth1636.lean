import RecordsChart1636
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
namespace Records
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
open Stitch
variable {D' : GroupCode V} {m' : SortKind} {s' : Cosets.Layer G}
open Expansion
variable {c' : Character s'.K D'} {u' : Coding s' c' X}

namespace Displays
variable (h : Displays u' m' r)
include h

theorem inverse (x) : inv V m' r (u'.val x) = u'.val x⁻¹ := h.neg x x
theorem comm (x y) : com V m' r (u'.val x) (u'.val y) = u'.val ⁅x,y⁆ := by
  rw [com,h.inverse,h.inverse,h.add,h.add,h.add,commutatorElement_def]

theorem operation (l : GoodAlphabet V m' L) (a : V.mem k L) (x y : Point G) :
    eval V r k (u'.val x) (u'.val y) = u'.val (m'.term s' k x y) := by
  cases m'
  · change L = V.two at l
    subst L
    rcases Conjugation.split_tag a with rfl|rfl
    · rw [SortKind.term,ite_eq_left rfl]
      exact h.add x y
    rw [SortKind.term,ite_eq_right (two_tags V).2.2.symm]
    exact h.neg x y
  rcases (l _).mp a with rfl|rfl|rfl|⟨_,e,_⟩
  · rw [SortKind.term,ite_eq_left rfl]
    exact h.mul x y
  · rw [SortKind.term,ite_eq_right (two_tags V).2.2.symm,ite_eq_left rfl]
    exact h.add x y
  · have q : V.two ≠ V.one := fun t => IU16410.not_self V V.one (t ▸ (two_tags V).2.1)
    rw [SortKind.term,ite_eq_right (nonempty_set (two_tags V).1),ite_eq_right q]
    exact h.neg x y
  exact (V.laws.empty_spec _ e).elim

theorem truth (l : GoodAlphabet V m' L) (a : m'.Models s' L E) :
    Equations.Satisfies V L E (Xs V r) (O V r) (eval V r) := by
  obtain ⟨f,m,v⟩ := V.func G.carrier X (fun x => u'.val (Point.read G x))
    (u'.df (DG.read (DF.input _))) (fun _ _ => u'.mem _)
  obtain ⟨I,n,w⟩ := V.func X G.carrier (fun x => (u'.get x).v)
    (u'.read (DF.input _)).val (fun _ _ => Point.mem _)
  have e (x : Point G) : V.ev f x.v = u'.val x := by rw [v _ x.mem,Point.read_v]
  have t : Balance.Image V L G.carrier G.id X (O V r) f I (m'.op s') (eval V r) := by
    refine ⟨⟨m,n,?_⟩,m'.ternary s',G.unit_mem,m'.closed s' L,(e 1).trans h.zero.symm,?_⟩
    · intro y b
      obtain ⟨x,rfl⟩ := u'.onto _ b
      rw [w _ b,u'.back,e]
    intro k x y z b c
    obtain ⟨x,rfl⟩ := Rings.all _ b
    obtain ⟨y,rfl⟩ := Rings.all _ c
    rw [m'.at_point,e,e,e,h.operation l z]
  rw [h.domain]
  exact t.equations a
end Displays
end Records
end Interval
end IU1636.Relative
