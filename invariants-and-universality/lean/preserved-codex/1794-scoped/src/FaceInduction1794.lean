import FaceTest1794
import FaceBeth1794
import Mathlib.Data.Fintype.Option

/-! The diagonal rank obstruction, constructed on actual products.
The new index is none and the old indices are some i. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794
open Cardinal InvariantsUniversality.MissingColors
universe u
variable {I : Type u} {κ : Cardinal.{u}}

def extend (X : I → Type u) (Y : Type u) : Option I → Type u
  | none => Y
  | some i => X i

variable {X : I → Type u} {Y : Type u}

def join (x : Tuple X) (y : Y) : Tuple (extend X Y)
  | none => y
  | some i => x i

def front (z : Tuple (extend X Y)) : Tuple X := fun i => z (some i)

def extendFace (i : I) (t : Face X i) (y : Y) : Face (extend X Y) (some i)
  | ⟨none,_⟩ => y
  | ⟨some j,h⟩ => t ⟨j, fun e => h (congrArg some e)⟩

theorem old_drop (i : I) (x : Tuple X) (y : Y) :
    dropFace (extend X Y) (some i) (join x y) = extendFace i (dropFace X i x) y := by
  funext j
  rcases j with ⟨_ | j,_⟩ <;> rfl

theorem last_drop (x : Tuple X) (y z : Y) :
    dropFace (extend X Y) none (join x y) = dropFace (extend X Y) none (join x z) := by
  funext j
  rcases j with ⟨_ | j,h⟩
  · exact (h rfl).elim
  · rfl

theorem extend_size (X : I → Type u) (Y : Type u) :
    #(Tuple (extend X Y)) = #(Tuple X) * #Y := by
  let e : Tuple (extend X Y) ≃ Tuple X × Y :=
    { toFun := fun z => (front z,z none)
      invFun := fun p => join p.1 p.2
      left_inv := by intro z; funext i; cases i <;> rfl
      right_inv := fun _ => rfl }
  rw [Cardinal.mk_congr e, mk_prod, lift_id, lift_id]

def stepRank (hc : ℵ₀ < κ.ord.cof) (w : Tuple X → Rank κ)
    (z : Tuple (extend X (Tuple X → Rank κ))) : Rank κ :=
  let _ := Cardinal.noMaxOrder hc.le
  max (w (front z)) (Order.succ (z none (front z)))

theorem step_unbounded (hc : ℵ₀ < κ.ord.cof) {w : Tuple X → Rank κ}
    (hw : ¬ ProjectionBounded (dropFace X) w) :
    ¬ ProjectionBounded (dropFace (extend X (Tuple X → Rank κ))) (stepRank hc w) := by
  let _ := Cardinal.noMaxOrder hc.le
  rintro ⟨h,hh⟩
  let Y := Tuple X → Rank κ
  let y : Y := fun x => h none (dropFace (extend X Y) none (join x w))
  let a (i : I) (t : Face X i) := h (some i) (extendFace i t y)
  obtain ⟨x,hx⟩ := exists_point_above_projection_bounds hw a
  obtain ⟨_ | i,hi⟩ := hh (join x y)
  · rw [last_drop x y w] at hi
    exact (Order.lt_succ (y x)).not_ge ((le_max_right _ _).trans hi)
  · rw [old_drop] at hi
    exact (hx i).not_ge ((le_max_left _ _).trans hi)

theorem first_unbounded (hc : ℵ₀ < κ.ord.cof) :
    ¬ ProjectionBounded (dropFace (fun _ : PUnit.{u+1} => Rank κ))
      (k := κ) (fun x => x PUnit.unit) := by
  let _ := Cardinal.noMaxOrder hc.le
  rintro ⟨h,hh⟩
  let e : Face (fun _ : PUnit.{u+1} => Rank κ) PUnit.unit :=
    fun j => False.elim (j.property (Subsingleton.elim _ _))
  let a := h PUnit.unit e
  obtain ⟨⟨⟩,ha⟩ := hh (fun _ => Order.succ a)
  have he : dropFace (fun _ : PUnit.{u+1} => Rank κ) PUnit.unit (fun _ => Order.succ a) = e := by
    funext j
    exact (j.property (Subsingleton.elim _ _)).elim
  rw [he] at ha
  exact (Order.lt_succ a).not_ge ha

theorem next_axis_size (hc : ℵ₀ < κ.ord.cof) (hs : #(Tuple X) < theta κ.ord.cof) :
    #(Tuple X → Rank κ) < theta κ.ord.cof := by
  have hm : κ.ord.cof < theta κ.ord.cof := stage_lt_theta _ 0
  rw [mk_arrow, lift_id, lift_id, rank_card]
  apply lt_of_le_of_lt (power_le_power_right (Cardinal.cantor κ.ord.cof).le)
  rw [← Cardinal.power_mul]
  exact (theta_strong hc.le).isStrongPrelimit
    (mul_lt_of_lt (hc.le.trans hm.le) hm hs)

/-- One axis for each of n slots, the whole product still strictly below θ.
The construction of the products and ranks only needs uncountable cofinality. -/
theorem obstruction (hc : ℵ₀ < κ.ord.cof) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (I : Type u) (_ : Fintype I) (X : I → Type u) (w : Tuple X → Rank κ),
      Fintype.card I = n ∧ (∀ i, #(X i) < theta κ.ord.cof) ∧
      #(Tuple X) < theta κ.ord.cof ∧ ¬ ProjectionBounded (dropFace X) w := by
  have hm : κ.ord.cof < theta κ.ord.cof := stage_lt_theta _ 0
  induction n,hn using Nat.le_induction with
  | base =>
    refine ⟨PUnit.{u+1},inferInstance,fun _ => Rank κ,fun x => x PUnit.unit,
      Fintype.card_punit,fun _ => (rank_card _).trans_lt hm,?_,first_unbounded hc⟩
    exact (Cardinal.mk_le_of_injective (f := fun x : PUnit.{u+1} → Rank κ => x PUnit.unit)
      (by intro x y he; funext i; cases i; exact he)).trans_lt ((rank_card _).trans_lt hm)
  | succ n _ ih =>
    obtain ⟨I,hI,X,w,hcard,hx,hs,hw⟩ := ih
    have hy := next_axis_size hc hs
    refine ⟨Option I,inferInstance,extend X (Tuple X → Rank κ),stepRank hc w,
      ?_,?_,?_,step_unbounded hc hw⟩
    · rw [Fintype.card_option,hcard]
    · rintro (_ | i)
      · exact hy
      · exact hx i
    · rw [extend_size]
      exact mul_lt_of_lt (hc.le.trans hm.le) hs hy

end IU1794
end
#print axioms IU1794.first_unbounded
#print axioms IU1794.step_unbounded
#print axioms IU1794.obstruction
