import MartinLR.Transfer.MeshCoefficient

/-! Remove the finite mesh tolerance by compactness, preserving both
coefficients and allowing arbitrary clopen integer weights. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

namespace Mesh
variable {b m w a : N M} {F : Γ → Fn M} {W X : Γ → N M}

open Charge
variable {d a₀ μ : N M} {E : N M → Prop} {P Q : Fn M}
namespace Comparison

theorem expand_sum (n k h : N M) (e : Inside f) :
    sigma (count (n+k) h) (spread (pow n) (pow k) h f) =
    count k h*sigma (count n h) f := by
  unfold count
  rw [powPlus]
  exact integral _ _ _ e

theorem exact_bound (e : LocalPred M E) (r : Inside P) (q : Inside Q)
    (p : 2≤d) (side : Prop) (l : N M)
    (u : ∀ R B, Exact h n (density side E (count n h) d) R B →
      a*(Q (pack (n+l) B h)*Q (pack (n+l) B h)) ≤ μ*P (pack (n+l) R h)) :
    let t := count (n+l) h
    d*d*(a*(sigma t Q*sigma t Q)) ≤ (d*d+1)*(μ*(sigma t P*t)) := by
  have v := regular side e p n h
  let H := fun i j (_ : N M) => a*(Q j*Q j) ≤ μ*P i
  have p' : Pred3D H := by
    intro _ _ _ _ _ i j _
    have y := (FnV.fixed q).call j
    exact (timesD (Num.const _) (timesD y y)).le (timesD (Num.const _) ((FnV.fixed r).call i))
  obtain ⟨k,w⟩ := force_cells (l:=l) v v p' (fun R B _ b _ => u R B b)
  let m := count (n+(l+k)) h
  have b : volume (pow (n+l)*pow k) h=m := by
    rw [←powPlus,show n+l+k=n+(l+k) by grind]; rfl
  simp only [b] at w
  have z : density side (expand n (l+k) h E) m d =
      scaled h n (l+k) (density side E (count n h) d) := by
    unfold density
    split
    · exact plus_expand e p _ _ _
    exact minus_expand e p _ _ _
  have f := mesh (a:=a) (μ:=μ) (eventD (pow n) (pow (l+k)) h e)
    (spread_in (pow (n+l)) (pow k) h r) (spread_in (pow (n+l)) (pow k) h q) p side
    (mul_pos (pow_pos (n+l)) (pow_pos k)) b (by
      intro i j x y u
      change Fits _ _ (density side (expand n (l+k) h E) m d) i j at u
      rw [z] at u
      exact w i j j x y y u u)
  unfold m at f
  rw [←show n+l+k=n+(l+k) by grind,expand_sum _ _ _ q,expand_sum _ _ _ r,count_add (n+l)] at f
  let t := count (n+l) h
  let c := count k h
  apply dropL (mul_pos (count_pos k h) (count_pos k h))
  rw [show d*d*(a*(c*sigma t Q*(c*sigma t Q)))=c*c*(d*d*(a*(sigma t Q*sigma t Q))) by grind,
    show (d*d+1)*(μ*(c*sigma t P*(c*t)))=c*c*((d*d+1)*(μ*(sigma t P*t))) by grind] at f
  exact f

theorem plain (p : Inside P) (q : Inside Q)
    (u : ∀ i, i<n → a*(Q i*Q i) ≤ μ*P i) :
    a*(sigma n Q*sigma n Q) ≤ μ*(sigma n P*n) := by
  have r := schwarz (inside_const 1) (inside_const 1) q (n:=n) (v:=1) (by intros;grind)
  rw [sum_const,show (fun i => Q i*Q i*1)=(fun i => Q i*Q i) by funext;grind,
    show 1*(sigma n Q*sigma n Q)=sigma n Q*sigma n Q by grind] at r
  have f := sigma_mono (fnProd (inside_const _) (fnProd q q)) (fnProd (inside_const _) p) u
  rw [sum_lmul _ (fnProd q q),sum_lmul _ p] at f
  apply ll (mul_lle a r)
  rw [show a*(sigma n (fun i => Q i*Q i)*(n*1))=a*sigma n (fun i => Q i*Q i)*n by grind,
    show μ*(sigma n P*n)=μ*sigma n P*n by grind]
  exact mul_rle f n

end Comparison
end Mesh
end Kernel
end CDF
end MartinLR.Transfer
