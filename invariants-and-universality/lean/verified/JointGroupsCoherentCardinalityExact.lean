module
public import JointGroupsHostTableExact
public import JointGroupsContinuumLowerExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups

def binaryResidues (p : ℕ) (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => binaryResidues p f n + if f n then p^n else 0

theorem binaryResidues_bound {p : ℕ} (hp : 2 ≤ p) (f : ℕ → Bool) (n : ℕ) :
    binaryResidues p f n < p^n := by
  induction n with
  | zero => simp [binaryResidues]
  | succ n ih =>
    have h := Nat.mul_le_mul_right (p^n) hp
    rw [two_mul,mul_comm p (p^n),← pow_succ] at h
    by_cases hf : f n = true
    · simpa [binaryResidues,hf] using (Nat.add_lt_add_right ih (p^n)).trans_le h
    · simpa [binaryResidues,hf] using ih.trans_le ((Nat.le_add_right (p^n) (p^n)).trans h)

theorem binaryResidues_reduce {p : ℕ} (hp : 2 ≤ p) (f : ℕ → Bool) {m n : ℕ} (hm : m ≤ n) :
    binaryResidues p f n % p^m = binaryResidues p f m := by
  induction n generalizing m with
  | zero =>
    have hm0 := Nat.eq_zero_of_le_zero hm
    simp [hm0,binaryResidues]
  | succ n ih =>
    rcases lt_or_eq_of_le hm with h|rfl
    · have hm' := Nat.le_of_lt_succ h
      have hd : p^m ∣ p^n := ⟨p^(n-m),by rw [← pow_add,Nat.add_sub_of_le hm']⟩
      have hpmod : p^n % p^m = 0 := Nat.mod_eq_zero_of_dvd hd
      have hz : (if f n then p^n else 0) % p^m = 0 := by split <;> simp [hpmod]
      rw [binaryResidues,Nat.add_mod,hz,add_zero,Nat.mod_mod,ih hm']
    · exact Nat.mod_eq_of_lt (binaryResidues_bound hp f _)

def fromBinary {p : ℕ} (hp : 2 ≤ p) (f : ℕ → Bool) : CoherentScalars p :=
  ⟨binaryResidues p f,binaryResidues_bound hp f,fun _ _ h => binaryResidues_reduce hp f h⟩

theorem fromBinary_injective {p : ℕ} (hp : 2 ≤ p) : Function.Injective (fromBinary hp) := by
  intro f g h
  funext n
  have hn := congrArg (fun (r : CoherentScalars p) => r.residue n) h
  have hn' := congrArg (fun (r : CoherentScalars p) => r.residue (n+1)) h
  change binaryResidues p f n = binaryResidues p g n at hn
  change binaryResidues p f n + (if f n then p^n else 0) =
    binaryResidues p g n + (if g n then p^n else 0) at hn'
  have hp' : 0 < p^n := pow_pos (by omega) _
  rw [hn] at hn'
  have hBit := Nat.add_left_cancel hn'
  cases hf : f n <;> cases hg : g n <;> simp [hf,hg] at hBit ⊢ <;> omega

theorem mk_coherent_scalars {p : ℕ} (hp : 2 ≤ p) : Cardinal.mk (CoherentScalars p) = 2 ^ ℵ₀ := by
  apply le_antisymm
  · have hi : Function.Injective (CoherentScalars.residue (p:=p)) :=
      fun a b h => CoherentScalars.extensionality (congrFun h)
    exact (Cardinal.mk_le_of_injective hi).trans_eq (by
      rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.mk_nat]
      exact Cardinal.power_self_eq le_rfl)
  · exact (show (2 : Cardinal) ^ ℵ₀ = Cardinal.mk (ℕ → Bool) by
      simp only [Cardinal.mk_arrow,Cardinal.lift_uzero,Cardinal.mk_bool,Cardinal.mk_nat]).trans_le
      (Cardinal.mk_le_of_injective (fromBinary_injective hp))

#print axioms mk_coherent_scalars
end IU.Root.Ch17.JointGroups
