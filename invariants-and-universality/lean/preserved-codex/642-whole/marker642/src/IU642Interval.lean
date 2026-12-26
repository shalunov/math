import IU642Ratio

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}


theorem digitBound (x : Real M) (n : N M) : digit4 x n + 1 ≤ 4 := by
  unfold digit4; split
  · rw [zero_add,show (4 : N M) = 1+3 by ring]; exact leP _ _
  rw [show (4 : N M) = (2+1)+1 by ring]; exact leP _ _

theorem codeUpper (x : Real M) (n : N M) : codeNum x (S n) + 1 ≤ (codeNum x n+1)*4 := by
  rw [codeS,add_assoc,add_mul,one_mul]
  exact monoR _ (digitBound x n)

theorem codeBounds (x : Real M) (n : N M) :
    0 < codeNum x n ∧ 4*(codeNum x n + 1) ≤ den n := by
  apply D.ind (r:=fun i => 0 < codeNum x i ∧ 4*(codeNum x i + 1) ≤ den i) _ _ _ n
  · repeat' first | with_reducible apply denDef | with_reducible apply codeDef | with_reducible apply dplus | with_reducible apply dprod | fo7
  · rw [code0,den0]
    constructor
    · rw [twoDef,addOne]; exact sPos _
    rw [show (16 : N M) = 4*(2+1)+4 by ring]; exact leP _ _
  intro i q
  constructor
  · rw [codeS]
    have o : (0:N M) < 4 := by rw [show (4:N M) = 3+1 by ring, addOne]; exact sPos _
    exact tll (mul_pos q.1 o) (leP _ _)
  rw [denS]
  exact ll (mul_le_mul_of_nonneg_left (codeUpper x i) (zle _)) (by
    rw [← mul_assoc]; exact mulMono q.2 _)

theorem denPos (n : N M) : 0 < den n := by
  have o : (0:N M) < 4 := by rw [show (4:N M) = 3+1 by ring, addOne]; exact sPos _
  exact tll (mul_pos o (by rw [addOne]; exact sPos _)) (codeBounds (blank M) n).2

theorem nested (x : Real M) {l n : N M} (h : l ≤ n) :
    codeNum x l * den n ≤ codeNum x n * den l ∧
    (codeNum x n + 1)*den l ≤ (codeNum x l + 1)*den n := by
  apply inRange h (P:=fun i => codeNum x l * den i ≤ codeNum x i * den l ∧
    (codeNum x i + 1)*den l ≤ (codeNum x l + 1)*den i)
  · repeat' first | with_reducible apply denDef | with_reducible apply codeDef | with_reducible apply dplus | with_reducible apply dprod | fo7
  · exact ⟨refl _,refl _⟩
  intro i _ _ z
  rw [denS]
  constructor
  · rw [codeS,← mul_assoc,add_mul,mul_right_comm (codeNum x i)]
    exact ll (mulMono z.1 _) (leP _ _)
  apply ll (mulMono (codeUpper x i) _)
  rw [mulDef,mul_right_comm,← mul_assoc]
  exact mulMono z.2 _

theorem sandwich {p q r s a b : N M} (hs : 0 < s) (e : p*s ≤ r*q)
    (h : r*b ≤ s*a) : p*b ≤ q*a := by
  apply (mul_le_mul_iff_left₀ hs).mp
  calc
    _ = p*s*b := by ring
    _ ≤ r*q*b := mulMono e _
    _ = r*b*q := by ring
    _ ≤ s*a*q := mulMono h _
    _ = _ := by ring
end IU823FO.CM642
