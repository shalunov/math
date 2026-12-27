import NTNBook

/-! Audit of the additional factorization clause of (E2).
Consecutive births force two different odd prime factors at the second
substitution. This uses only the printed divisibilities and (4.4), even
if the index of the single prime in (E2) is shifted. -/
noncomputable section
namespace ToralAbC.Nested
open Symbolic Window

def countAt (B : Book Bits) (e : Tolerances) (n : ℕ) :=
  ((B.path e).step e n).k.val / ((B.path e).phase e n).s.val

theorem count_exact (B : Book Bits) (e : Tolerances) (n : ℕ) :
    ((B.path e).phase e n).s.val * countAt B e n = ((B.path e).step e n).k.val :=
  Nat.mul_div_cancel' (B.entry e n).divides

theorem count_real (B : Book Bits) (e : Tolerances) (n : ℕ) (w : Word Bits (n+1)) :
    let W := B.entry e n
    ∀ j x, Fintype.card {i // W.letters w (i,j) = x} = countAt B e n :=
  (B.entry e n).uniform w

theorem inherited_divisor (B : Book Bits) (e : Tolerances) (n : ℕ) :
    ((B.path e).step e n).k.val ∣ ((B.path e).step e (n+1)).k.val := by
  let R := B.path e
  have hk : (R.step e n).k.val ∣ (R.phase e (n+1)).a.q := by
    rw [R.recurrence e]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hk _) _

theorem prime_forced {k f p r b d : ℕ} (hp : p.Prime) (hp' : 2 < p) (hr : r.Prime)
    (hk : k = 2^b*f) (hd : p ∣ k) (hf : f = r^2*2^d) : p = r := by
  have h₂ {l : ℕ} (h : p ∣ 2^l) : False :=
    hp'.not_ge (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h))
  rw [hk,hf] at hd
  have h := (hp.dvd_mul.mp hd).resolve_left h₂
  exact (Nat.prime_dvd_prime_iff_eq hp hr).mp
    (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h).resolve_right h₂))

theorem successive_primes (B : Book Bits) (e : Tolerances) (n : ℕ)
    {p q b : ℕ} (hp : p.Prime) (hq : q.Prime) (hp' : 2 < p) (hlt : p < q)
    (hd : p ∣ ((B.path e).step e n).k.val)
    (hd' : q ∣ ((B.path e).step e (n+1)).k.val)
    (hs : ((B.path e).phase e (n+1)).s.val = 2^b) :
    ¬ ∃ r d : ℕ, r.Prime ∧ countAt B e (n+1) = r^2*2^d := by
  rintro ⟨r,d,hr,hf⟩
  have hk := (count_exact B e (n+1)).symm
  rw [hs] at hk
  exact hlt.ne ((prime_forced hp hp' hr hk (hd.trans (inherited_divisor B e n)) hf).trans
    (prime_forced hq (hp'.trans hlt) hr hk hd' hf).symm)

namespace Plan
variable (P : Plan) (B : Book Bits) (e : Tolerances)

theorem entry_primes :
    P.p₀ ∣ (((P.book B).path e).step e 0).k.val ∧
    P.p₁ ∣ (((P.book B).path e).step e 1).k.val := by
  have aux (p L U D : ℕ) : p ∣ D*(U*width p L) := by
    rw [width_eq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _) _) _) _
  constructor
  · change P.p₀ ∣ Twist.blocks 0 _ * ((P.book B).entry e 0).c.val
    rw [P.first_entry]
    exact aux _ _ _ _
  · change P.p₁ ∣ Twist.blocks 1 _ * ((P.book B).entry e 1).c.val
    rw [P.second_entry]
    exact aux _ _ _ _

theorem multiplicity :
    ¬ ∃ r d : ℕ, r.Prime ∧ countAt (chosen.book B) e 1 = r^2*2^d := by
  have hp : 2 < Scale.p 1 := Scale.p_mono (by decide : 0 < 1)
  obtain ⟨h₀,h₁⟩ := chosen.entry_primes B e
  refine successive_primes (chosen.book B) e 0 (b := (4*Scale.E 1)*2)
    (Scale.p_prime 1) (Scale.p_prime 2) hp (Scale.p_mono (by decide)) h₀ h₁ ?_
  change (chosen.frame B e 1).s.val = _
  rw [first_height, oldRows,A,chosen_sizes.1,← pow_mul]

end Plan
end ToralAbC.Nested
