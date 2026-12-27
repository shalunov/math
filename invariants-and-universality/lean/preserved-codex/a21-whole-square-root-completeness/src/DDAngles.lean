import DDUniform
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical


variable (n : ℕ) (θ : Angle)

def clock (m : Fin θ.q) (d : Fin (Twist.blocks n θ.q)) (r : Fin θ.q) : Fin θ.q :=
  ⟨(r.val+residue n θ m.val d.val)%θ.q,Nat.mod_lt _ θ.pos⟩

theorem clock_inj (m : Fin θ.q) (d : Fin (Twist.blocks n θ.q)) :
    Injective (clock n θ m d) := by
  intro r s h
  have hh : r.val+residue n θ m.val d.val ≡ s.val+residue n θ m.val d.val [MOD θ.q] :=
    congrArg Fin.val h
  exact Fin.ext ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) hh).eq_of_lt_of_lt r.isLt s.isLt)

def clockEquiv (m : Fin θ.q) (d : Fin (Twist.blocks n θ.q)) : Equiv.Perm (Fin θ.q) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (clock_inj n θ m d))

def evenStripe (h : Fin (2^n)) (i : Fin θ.q) : Fin (Twist.blocks n θ.q) :=
  ⟨2*(finProdFinEquiv (h,i)).val,by
    rw [Twist.blocks_eq,Twist.M]
    have hh := (finProdFinEquiv (h,i)).isLt
    omega⟩

theorem odd_index (h : Fin (2^n)) (i : Fin θ.q) :
    (finRotate _ (evenStripe n θ h i)).val = (evenStripe n θ h i).val+1 := by
  have ht : (evenStripe n θ h i).val+1 < Twist.blocks n θ.q := by
    change 2*(finProdFinEquiv (h,i)).val+1 < Twist.blocks n θ.q
    rw [Twist.blocks_eq,Twist.M]
    have := (finProdFinEquiv (h,i)).isLt
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt ht))
  generalize evenStripe n θ h i = d at *
  revert d
  rw [hk]
  intro d ht
  obtain ⟨r,hr⟩ := d
  exact congrArg Fin.val (finRotate_of_lt (n:=k) (k:=r) (by change r+1 < k+1 at ht; omega))

theorem offsets (h : Fin (2^n)) (i : Fin θ.q) :
    Twist.offset n θ.q (evenStripe n θ h i).val = 0 ∧
    Twist.offset n θ.q (finRotate _ (evenStripe n θ h i)).val = (i.val+1)%θ.q := by
  rw [odd_index]
  let k := (finProdFinEquiv (h,i)).val
  have hh : 2*k+1 < 2^(n+1)*θ.q := by
    rw [pow_succ,mul_comm _ 2,mul_assoc]
    have hk : k < 2^n*θ.q := (finProdFinEquiv (h,i)).isLt
    omega
  change Twist.offset n θ.q (2*k) = 0 ∧ Twist.offset n θ.q (2*k+1) = _
  rw [Twist.offset,Twist.offset,ite_eq_left (by omega : 2*k < 2^(n+1)*θ.q),
    ite_eq_left hh,ite_eq_left (by omega : 2*k%2=0),ite_eq_right (by omega : ¬(2*k+1)%2=0)]
  rw [show (2*k+1+1)/2 = k+1 by omega]
  unfold k
  rw [finProdFinEquiv_apply_val,add_right_comm,Nat.add_mul_mod_self_left]
  exact ⟨rfl,rfl⟩

end ToralAbC.Nested.Descent.Shift.Paired
