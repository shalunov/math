import DGNativeTorusJoin
namespace ToralAbC.Nested.DualGauge
open MeasureTheory
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel TraceGauge Decoration
open Descent.Shift
noncomputable section
local instance : MeasurableSpace Letter := borel Letter
local instance : BorelSpace Letter := ⟨rfl⟩

theorem projected_row_surjective (T : Trees) {n t : Nat} (ht : t ≤ Variable.rank T n) :
    Function.Surjective (π T ht) := by
  intro v
  let u := (expose T ht) v
  let x : Code n (Variable.rank T n+1) := fun i =>
    if h : i.val<t then u ⟨i.val,h⟩ else 0
  refine ⟨(code T n).symm x,?_⟩
  apply (expose T ht).injective
  rw [expose_row,Equiv.apply_symm_apply]
  funext i
  change (if h : i.val<t then u ⟨i.val,h⟩ else 0) = u i
  rw [dite_eq_left i.isLt]

def canonicalProjectedRow (T : Trees) {n t : Nat} (ht : t ≤ Variable.rank T n)
    (c : Q T ht) : Row T n :=
  Classical.choose (projected_row_surjective T ht c)

theorem projected_canonical (T : Trees) {n t : Nat} (ht : t ≤ Variable.rank T n) (c : Q T ht) :
    π T ht (canonicalProjectedRow T ht c) = c :=
  Classical.choose_spec (projected_row_surjective T ht c)

def reflectOriginPredictor (T : Trees) (e : Tolerances) {n t : Nat}
    (ht : t ≤ Variable.rank T (n+2)) (g : Branch.Vector) (x : Tape Letter) : Letter :=
  match decodeCenter T e n x with
  | none => beginMark
  | some (z,j) =>
    cyclic (twisted T e (n+2) (canonicalProjectedRow T ht (move T ht g (π T ht j))))
      ((angleAt T e (n+2)).q-1+z)

theorem reflectOriginPredictor_measurable (T : Trees) (e : Tolerances) {n t : Nat}
    (ht : t ≤ Variable.rank T (n+2)) (g : Branch.Vector) :
    Measurable (reflectOriginPredictor T e ht g) := by
  let _ : MeasurableSpace (Option (CenterAddress T n)) := ⊤
  let _ : DiscreteMeasurableSpace (Option (CenterAddress T n)) := ⟨fun _ => trivial⟩
  let f : Option (CenterAddress T n) → Letter := fun p =>
    match p with
    | none => beginMark
    | some (z,j) =>
      cyclic (twisted T e (n+2) (canonicalProjectedRow T ht (move T ht g (π T ht j))))
        ((angleAt T e (n+2)).q-1+z)
  change Measurable (f ∘ decodeCenter T e n)
  exact Measurable.of_discrete.comp (decodeCenter_measurable T e n)

theorem reflect_origin_eq_on_witness (T : Trees) (e : Tolerances) {n t : Nat}
    (ht : t ≤ Variable.rank T (n+2)) (g : Branch.Vector) (x y : Tape Letter)
    (A B : ℤ) (j k : Row T (n+2))
    (hx : centerAt T e n x (A,j)) (hy : centerAt T e n y (B,k))
    (hp : π T ht k = move T ht g (π T ht j))
    (hB : B = 1-(angleAt T e (n+2)).q-A)
    (hread : cyclic (twisted T e (n+2) (canonicalProjectedRow T ht (π T ht k)))
          (-(B:ℤ)) = cyclic (twisted T e (n+2) k) (-B)) :
    reflectOriginPredictor T e ht g x = y 0 := by
  unfold reflectOriginPredictor
  rw [(decodeCenter_some T e n x _).mpr hx]
  have hp' : ((angleAt T e (n+2)).q:ℤ)-1+A = -B := by omega
  change cyclic (twisted T e (n+2) (canonicalProjectedRow T ht (move T ht g (π T ht j))))
      ((angleAt T e (n+2)).q-1+A) = _
  rw [← hp,hp',hread]
  obtain ⟨h₁,h₂,_,hy',_⟩ := hy
  have hsize := size_twisted T e (n+2) k
  have hb : ((-B).toNat:ℤ) = -B := Int.toNat_of_nonneg (by omega)
  have hLt : (-B).toNat < (twisted T e (n+2) k).length := by
    change B ≤ 0 at h₁
    change 0 < B+(angleAt T e (n+2)).q at h₂
    omega
  have hh := hy' ((-B).toNat) hLt
  rw [hb,add_neg_cancel] at hh
  rw [cyclic,Int.emod_eq_of_lt (by omega) (by omega),hh,Option.getD_some]
end
end ToralAbC.Nested.DualGauge
