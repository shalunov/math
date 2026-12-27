import Lean
set_option warningAsError true
namespace ToralAbC.Nested.DualGauge.Native
theorem address_raw (D q p i r : Nat) (hr : r < D) (hq : 0 < q) :
    ((D*i+r)*(p*D+1)) % (D*q) = D * (((D*i+r)*p+i) % q) + r := by
  let m := D*i+r
  let z := m*p+i
  have he : (D*i+r)*(p*D+1) = D*z+r := by
    change m * (p*D+1) = D*(m*p+i)+r
    simp only [Nat.mul_add, Nat.mul_one]
    rw [← Nat.mul_assoc m p D]
    change m*p*D+(D*i+r) = D*(m*p)+D*i+r
    ac_rfl
  rw [he]
  have hz := Nat.mod_add_div z q
  change (D*z+r) % (D*q) = D * (z % q) + r
  calc
    _ = (D*(z%q + q*(z/q))+r) % (D*q) := by rw [hz]
    _ = _ := by
      simp only [Nat.mul_add, ← Nat.mul_assoc]
      rw [show D * (z % q) + D * q * (z/q) + r =
          D * (z % q) + r + D * q * (z/q) by ac_rfl]
      rw [Nat.add_mul_mod_self_left]
      apply Nat.mod_eq_of_lt
      have hh := Nat.mul_le_mul_left D (Nat.succ_le_of_lt (Nat.mod_lt z hq))
      rw [Nat.mul_succ] at hh
      omega
/-- Recover the sheet, actual within-sheet box, and microtime after rotating. -/
theorem address_digits (k l q p i z t : Nat) (hz : z < k)
    (ht : t < l*q) (hq : 0 < q) :
    let W := l*q
    let D := k*W
    let m := D*i+z*W+t
    let x := (m * (p*D+1)) % (D*q)
    x / D = (m*p+i) % q ∧ x % D / W = z ∧ x % D % W = t := by
  intro W D m x
  have hW : 0 < W := Nat.zero_lt_of_lt ht
  have hD : 0 < D := Nat.mul_pos (Nat.zero_lt_of_lt hz) hW
  have hr : z*W+t < D := by
    have hh := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hz)
    rw [Nat.succ_mul] at hh
    change z*W+t < k*W
    omega
  have hm : m = D*i+(z*W+t) := Nat.add_assoc .. 
  have h := address_raw D q p i (z*W+t) hr hq
  rw [←hm] at h
  change x = D*((m*p+i)%q)+(z*W+t) at h
  rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hd : (D*((m*p+i)%q)+(z*W+t))/D = (m*p+i)%q := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hp : (z*W+t)/W = z := by
    rw [show z*W+t = t+W*z by ac_rfl, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt ht, Nat.zero_add]
  have ht' : (z*W+t)%W = t := by
    rw [show z*W+t = t+W*z by ac_rfl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  exact ⟨hd,hp,ht'⟩
#print axioms address_digits
end ToralAbC.Nested.DualGauge.Native
#print axioms ToralAbC.Nested.DualGauge.Native.address_raw
