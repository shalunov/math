import IU642Greedy

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}


theorem budget {c d k f t : N M} (e : c ≤ k) (h : 0 < t) (q : d ≤ f) :
    c*d ≤ k*(f*t) := by
  have u : f ≤ f*t := by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (show (1:N M) ≤ t from Sle.mpr h) (zle f)
  exact ll (mulMono e d) (mul_le_mul_of_nonneg_left (ll q u) (zle _))

theorem controlledStep {p q k a b f i d : N M}
    (hp : p*2 ≤ q) (hk : q ≤ k) (hi : 0 < i)
    (u : p*b ≤ q*a+k*f) (v : q*a ≤ (p+1)*b+k*f)
    (w : (q*a ≤ (p+1)*b ∧ d=f) ∨ (p*b ≤ q*a ∧ d=0)) :
    p*(b*i+2*f) ≤ q*(a*i+d)+k*(f*i) ∧
    q*(a*i+d) ≤ (p+1)*(b*i+2*f)+k*(f*i) := by
  rcases w with ⟨h,rfl⟩|⟨h,rfl⟩
  · constructor
    · calc
        _ = p*b*i+p*2*d := by ring
        _ ≤ (q*a+k*d)*i+q*d := add_le_add (mulMono u _) (mulMono hp _)
        _ = _ := by ring
    calc
      _ = q*a*i+q*d := by ring
      _ ≤ (p+1)*b*i + k*(d*i) := add_le_add (mulMono h _) (budget hk hi (refl _))
      _ ≤ _ := by rw [mul_add (p+1),← mul_assoc (p+1)]; exact monoL _ (leP _ _)
  constructor
  · calc
      _ = p*b*i+p*2*f := by ring
      _ ≤ q*a*i+k*(f*i) := add_le_add (mulMono h _) (budget (ll hp hk) hi (refl _))
      _ = _ := by ring
  calc
    _ = q*a*i := by ring
    _ ≤ ((p+1)*b+k*f)*i := mulMono v _
    _ ≤ _ := by rw [add_mul,mul_add (p+1),← mul_assoc (p+1),mul_assoc k]; exact monoL _ (leP _ _)

theorem scaleEarly {a b : Real M} {l n : N M} (e : n ≤ l) :
    num a b n ≤ num a b l * fac n := by
  apply boundEarlier e
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (show (1:N M) ≤ fac l from Sle.mpr (facPos _)) (zle (num a b l))

variable {r x y z : Real M}

theorem Moves.limits (h : Moves r x y z) (l : N M) :
    (codeNum r l ⊙ weightSum x y z) ≼ₕ (den l ⊙ num y z) ∧
    (den l ⊙ num y z) ≼ₕ ((codeNum r l + 1) ⊙ weightSum x y z) := by
  let p := codeNum r l
  let q := den l
  let b := weightSum x y z
  let a := num y z
  let k := p*b l + q*a l + q
  have hp : p*2 ≤ q := by
    apply ll _ (codeBounds r l).2
    rw [show 4*(codeNum r l+1) = p*2 + (p*2+4) by dsimp [p]; ring]
    exact leP _ _
  have hk : q ≤ k := leQ _ _
  have early (n) (e : n ≤ l) : p*b n ≤ q*a n + k*fac n ∧ q*a n ≤ (p+1)*b n + k*fac n := by
    have ab : a n ≤ a l*fac n := scaleEarly e
    have bb : b n ≤ b l*fac n := by
      unfold b weightSum more
      rw [add_mul,add_mul]
      exact add_le_add (add_le_add (scaleEarly e) (scaleEarly e)) (scaleEarly e)
    constructor
    · apply ll _ (leQ _ _)
      apply ll (mul_le_mul_of_nonneg_left bb (zle _))
      rw [← mul_assoc]
      exact mulMono (ll (leP _ _) (leP _ _)) _
    apply ll _ (leQ _ _)
    apply ll (mul_le_mul_of_nonneg_left ab (zle _))
    rw [← mul_assoc]
    exact mulMono (ll (leQ _ _) (leP _ _)) _
  have bound (n) : p*b n ≤ q*a n + k*fac n ∧ q*a n ≤ (p+1)*b n + k*fac n := by
    rcases le_total n l with e|e
    · exact early _ e
    apply inRange e (P:=fun i => p*b i ≤ q*a i + k*fac i ∧ q*a i ≤ (p+1)*b i + k*fac i)
    · unfold b a weightSum more; mdef
    · exact early l (refl _)
    intro i u _ t
    change p*weightSum x y z (S i) ≤ q*num y z (S i)+k*fac (S i) ∧
      q*num y z (S i) ≤ (p+1)*weightSum x y z (S i)+k*fac (S i)
    rw [numStep,h.growth,facS]
    apply controlledStep hp hk (sPos _) t.1 t.2
    obtain ⟨lo,hi⟩ := nested r u
    rcases h i with ⟨v,w,_⟩|⟨v,w,_⟩
    · left
      refine ⟨?_,w⟩
      apply (mul_le_mul_iff_left₀ (denPos i)).mp
      calc
        _ = den i*num y z i*q := by ring
        _ ≤ codeNum r i * b i * q := mulMono v _
        _ ≤ (codeNum r i+1) * b i * q := mulMono (mulMono (leP _ _) _) _
        _ = (codeNum r i+1)*den l*b i := by dsimp [q]; ring
        _ ≤ (p+1)*den i*b i := mulMono hi _
        _ = _ := by dsimp [b]; ring
    exact .inr ⟨sandwich (denPos _) lo v,w⟩
  exact ⟨⟨k,fun n => (bound n).1⟩,⟨k,fun n => (bound n).2⟩⟩
end IU823FO.CM642
