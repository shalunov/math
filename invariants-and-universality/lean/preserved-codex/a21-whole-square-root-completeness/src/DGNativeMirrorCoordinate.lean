import DGNativeDecode
namespace ToralAbC.Symbolic.Decoration

private theorem copies_width_sub (q l : Nat) (hl : 1 ≤ l) :
    (l-1)*q+q=l*q := by
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hl]

theorem actual_mirrored_payload_coordinate (n : Nat) (a : Angle) (l m d i : Nat)
    (hl : 2 ≤ l) (hm : m<a.q) (hd : d<Twist.blocks n a.q) :
    let r := residue n a m d
    let s := residue n a (a.q-1-m) (Twist.blocks n a.q-1-d)
    let p := a.q-r
    let b := i-p
    let t := l*a.q-1-i
    p ≤ i → b < (l-1)*a.q → (r ≠ 0 ∨ i < (l-1)*a.q) →
    a.q-s ≤ t ∧ t-(a.q-s) < (l-1)*a.q ∧
      (t-(a.q-s))%a.q = a.q-1-b%a.q := by
  dsimp only
  let r := residue n a m d
  let s := residue n a (a.q-1-m) (Twist.blocks n a.q-1-d)
  let p := a.q-r
  let b := i-p
  let t := l*a.q-1-i
  change p ≤ i → b < (l-1)*a.q → (r ≠ 0 ∨ i < (l-1)*a.q) →
    a.q-s ≤ t ∧ t-(a.q-s) < (l-1)*a.q ∧ (t-(a.q-s))%a.q = a.q-1-b%a.q
  intro hp hb hg
  have hq := a.pos
  have hwidth : (l-1)*a.q+a.q=l*a.q := copies_width_sub a.q l (by omega)
  have hmod : ∀ M : Nat, b<M*a.q → (M*a.q-1-b)%a.q = a.q-1-b%a.q := by
    intro M hM
    have hr := Nat.mod_lt b hq
    have hB := Nat.mod_add_div b a.q
    have hdiv : b/a.q < M := (Nat.div_lt_iff_lt_mul hq).mpr hM
    have hsum : (M-1-b/a.q)*a.q + a.q + a.q*(b/a.q) = M*a.q := by
      have he : (M-1-b/a.q)+1+b/a.q=M := by omega
      calc
        _ = ((M-1-b/a.q)+1+b/a.q)*a.q := by ring
        _ = _ := by rw [he]
    have he : M*a.q-1-b = (M-1-b/a.q)*a.q + (a.q-1-b%a.q) := by omega
    rw [he,Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
  rcases actual_residue_pair n a m d hm hd with hh|hh
  · change r=0 ∧ s=0 at hh
    have hi := hg.resolve_left (by omega)
    have hwidth' : (l-2)*a.q+a.q=(l-1)*a.q := by
      have hh := copies_width_sub a.q (l-1) (by omega)
      simpa only [show l-1-1=l-2 by omega] using hh
    have ht : t-(a.q-s) = (l-2)*a.q-1-b := by dsimp [t,b,p]; omega
    refine ⟨?_,?_,?_⟩
    · dsimp [t,p,b] at *
      omega
    · dsimp [t,p,b] at *
      omega
    · rw [ht,hmod (l-2) (by dsimp [b,p]; omega)]
  · change r+s=a.q at hh
    have ht : t-(a.q-s) = (l-1)*a.q-1-b := by dsimp [t,b,p]; omega
    refine ⟨?_,?_,?_⟩
    · dsimp [t,p,b] at *
      omega
    · rw [ht]
      omega
    · rw [ht,hmod (l-1) hb]
end ToralAbC.Symbolic.Decoration
