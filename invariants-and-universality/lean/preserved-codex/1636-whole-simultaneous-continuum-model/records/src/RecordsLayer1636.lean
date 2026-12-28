import RecordsCenter1636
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

namespace Bundle
variable (C : Bundle V m' I) (proofs : ∀ i, V.mem i I → Pass D' m' L E i)

def layer : Cosets.Layer C.H where
  K := C.zone
  central := C.central (fun i a => (proofs i a).2.2.2.1)
  br := C.product
  df a b := combineDF (brDF V m') I a.val b.val
  left := by
    intro x y z
    apply C.ext
    intro i e
    simp only [C.prod e,C.atProd e]
    exact ((proofs i e).2.2.1 _ _ _ (C.mem e x) (C.mem e y) (C.mem e z)).1
  right := by
    intro x y z
    apply C.ext
    intro i e
    simp only [C.prod e,C.atProd e]
    exact ((proofs i e).2.2.1 _ _ _ (C.mem e x) (C.mem e y) (C.mem e z)).2
  range := by
    intro x y i e
    rw [C.atProd e]
    exact ((proofs i e).2.2.2.1.2 _ _ (C.mem e x) (C.mem e y)).1
  kill := by
    intro x a y
    constructor
    · apply C.ext
      intro i e
      rw [C.atProd e,C.one e]
      exact (((proofs i e).2.2.2.1.2 _ _ (C.mem e x) (C.mem e y)).2.2 (a _ e)).2.2.1
    apply C.ext
    intro i e
    rw [C.atProd e,C.one e]
    exact (((proofs i e).2.2.2.1.2 _ _ (C.mem e x) (C.mem e y)).2.2 (a _ e)).2.2.2.1

theorem legal : m'.Legal (C.layer proofs) := by
  cases m'
  · intro x y
    apply C.ext
    intro i a
    rw [C.comm a]
    exact (C.atProd a _ _).trans ((proofs i a).2.2.2.2.2.1 _ _ (C.mem a x) (C.mem a y))
  intro x y
  apply C.ext
  intro i a
  rw [C.prod a,C.prod a]
  exact (proofs i a).2.2.2.2.2.1 _ _ (C.mem a x) (C.mem a y)

theorem atTerm (l : GoodAlphabet V m' L) (a : V.mem i I) (b : V.mem k L)
    (x y : Point C.H) : C.get (m'.term (C.layer proofs) k x y) i =
      eval V i k (C.get x i) (C.get y i) := by
  have n : C.get x⁻¹ i = eval V i (invTag V m') (C.get x i) (C.get y i) :=
    (C.neg a x).trans (((C.tables _ a).2.1 _ _ (C.mem a x) (C.mem a y)).2.2.2.symm)
  cases m'
  · change L = V.two at l
    subst L
    rcases Conjugation.split_tag b with rfl|rfl
    · rw [SortKind.term,ite_eq_left rfl]
      exact C.prod a x y
    rw [SortKind.term,ite_eq_right (two_tags V).2.2.symm]
    exact n
  rcases (l _).mp b with rfl|rfl|rfl|⟨_,e,_⟩
  · rw [SortKind.term,ite_eq_left rfl]
    exact C.atProd a x y
  · rw [SortKind.term,ite_eq_right (two_tags V).2.2.symm,ite_eq_left rfl]
    exact C.prod a x y
  · have q : V.two ≠ V.one := fun t => IU16410.not_self V V.one (t ▸ (two_tags V).2.1)
    rw [SortKind.term,ite_eq_right (nonempty_set (two_tags V).1),ite_eq_right q]
    exact n
  exact (V.laws.empty_spec _ e).elim
end Bundle
end Records
end Interval
end IU1636.Relative
