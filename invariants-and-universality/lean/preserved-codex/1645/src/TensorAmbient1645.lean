import TensorStalk1645
import Mathlib.Algebra.Group.Pi.Lemmas

/-! One ambient abelian group for all ultrafilters, tensor names and
sorts. Input and output sections use distinct coordinates. The ambient
tensor reads each input from its own coordinate, and returns the result
in the output coordinate of the same tensor and ultrafilter. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 IU1632
open scoped Classical
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {a : Cardinal.{u}}

namespace TensorProductHost

structure Key (B I : Type u) [CompleteBooleanAlgebra B] (a : Cardinal.{u}) where
  T : TensorName B I a
  h : T.Laws ⊤
  U : Ultra B

abbrev Addr (B I : Type u) [CompleteBooleanAlgebra B] (a : Cardinal.{u}) :=
  Key B I a × Option I

def family (r : Addr B I a) : GroupName B a :=
  match r.2 with
  | none => r.1.T.output
  | some i => r.1.T.input i

theorem abelian (r : Addr B I a) : (family r).abelian ⊤ := by
  rcases r with ⟨k,_ | i⟩
  · exact k.h.out
  · exact k.h.inputs i

abbrev Fiber (r : Addr B I a) := Stalk (abelian r).1 r.1.U

local instance (r : Addr B I a) : CommGroup (Fiber r) := Stalk.commGroup (abelian r) r.1.U

abbrev Host (B I : Type u) [CompleteBooleanAlgebra B] (a : Cardinal.{u}) :=
  (r : Addr B I a) → Fiber r

def place (r : Addr B I a) (x : Val B a) : Host B I a :=
  Pi.mulSingle (M := Fiber) r (Stalk.map (abelian r).1 r.1.U x)

theorem sectionMap (r : Addr B I a) : SectionMap r.1.U (family r) (place r) where
  unit := by unfold place; rw [Stalk.map_unit, Pi.mulSingle_one]
  eq x y hx hy :=
    (Stalk.map_eq (abelian r).1 r.1.U hx hy).trans
      (Pi.mulSingle_injective (M := Fiber) r).eq_iff.symm
  mul x y hx hy := by
    unfold place
    rw [Stalk.map_mul _ _ hx hy, Pi.mulSingle_mul]

def read (k : Key B I a) (x : I → Host B I a) : TensorStalk.Tuple k.h k.U :=
  fun i => (x i) (k,some i)

def op (x : I → Host B I a) : Host B I a
  | (k,none) => TensorStalk.op k.h k.U (read k x)
  | (_,some _) => 1

theorem read_update (k : Key B I a) (x : I → Host B I a) (i : I) (y : Host B I a) :
    read k (Function.update x i y) = Function.update (read k x) i (y (k,some i)) := by
  funext j
  by_cases e : j = i
  · subst j
    simp only [read,Function.update_self]
    exact (Function.update_self i _ (read k x)).symm
  · simp only [read,Function.update_of_ne e]
    exact (Function.update_of_ne e _ (read k x)).symm

theorem add [Finite I] (x : I → Host B I a) (i : I) (y : Host B I a) :
    op (Function.update x i (x i * y)) = op x * op (Function.update x i y) := by
  funext r
  rcases r with ⟨k,_ | j⟩
  · change TensorStalk.op k.h k.U (read k (Function.update x i (x i * y))) =
      TensorStalk.op k.h k.U (read k x) * TensorStalk.op k.h k.U (read k (Function.update x i y))
    rw [read_update, read_update]
    exact TensorStalk.add k.h k.U (read k x) i (y (k,some i))
  · exact (one_mul (1 : Fiber (k,some j))).symm

theorem place_same (r : Addr B I a) (x : Val B a) :
    place r x r = Stalk.map (abelian r).1 r.1.U x := Pi.mulSingle_eq_same _ _

theorem place_other {r s : Addr B I a} (e : s ≠ r) (x : Val B a) :
    place r x s = 1 := Pi.mulSingle_eq_of_ne e _

theorem compatible [Finite I] [Nonempty I] (k : Key B I a) (x : I → Val B a)
    (hx : k.T.typed ⊤ x) :
    place (k,none) (k.T.op x) = op (fun i => place (k,some i) (x i)) := by
  funext r
  rcases r with ⟨m,_ | j⟩
  · by_cases e : m = k
    · subst m
      rw [place_same]
      exact (TensorStalk.op_at k.h k.U (z := read k (fun i => place (k,some i) (x i)))
        hx (fun i => (place_same (k,some i) (x i)).symm)).symm
    · have h : read m (fun i => place (k,some i) (x i)) = fun _ => 1 := by
        funext i
        exact place_other (fun z => e (congrArg Prod.fst z)) _
      rw [place_other (fun z => e (congrArg Prod.fst z))]
      change 1 = TensorStalk.op m.h m.U (read m (fun i => place (k,some i) (x i)))
      rw [h, TensorStalk.op_one]
  · exact place_other (r := (k,none)) (s := (m,some j)) (by simp) _

def ambient [Finite I] [Nonempty I] : TensorAmbient B I a where
  X := Host B I a
  op := op
  add := add
  fits T h U := by
    let k : Key B I a := ⟨T,h,U⟩
    exact ⟨fun i => place (k,some i), place (k,none), fun i => sectionMap (k,some i),
      sectionMap (k,none), compatible k⟩

end TensorProductHost

theorem tensorAmbient [Finite I] [Nonempty I] (a : Cardinal.{u}) : Nonempty (TensorAmbient B I a) :=
  ⟨TensorProductHost.ambient⟩

end IU1645
end

#print axioms IU1645.TensorProductHost.sectionMap
#print axioms IU1645.TensorProductHost.add
#print axioms IU1645.TensorProductHost.compatible
#print axioms IU1645.tensorAmbient
