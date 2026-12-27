import IU222GridExchange
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Switch
set_option maxHeartbeats 8000000
variable {T L : N M → Real M → N M} {f g : Fn M} {k n b d i j p q a : N M}
    {G : M.obj} {x C E r s u v w : Real M} {P Q : Real M → Prop}
    {Y F : Real M → Real M}


open IU863.Labels.Walsh Lean.Grind.OrderedRing
set_option maxHeartbeats 12000000
variable {m c h : N M} {A₀ B₀ : Real M → Z M}


open Directions
variable {B D : N M → Real M → Z M} {H R : Z M} {z : N M}
local notation "Σₜ" => IU863.Labels.Walsh.total


variable {B₀₀ : Real M → Real M → Z M} {l : N M}


variable {Y₀ : N M → Real M → Real M}

def Quiet (m k : N M) (R : Z M) (B : Real M → Real M → Z M)
    (n : N M) (Y : N M → Real M → Real M) :=
  ∀ i, i < n → Thin (fun r => ¬ volume k * delta m B r (Y i r) ≤ R) k

theorem costs_bound (v : ZRR B₀₀) (f : Grid l B₀₀) (j : Actions M Y₀)
    (t : ∀ i r s, Agree r s l → Agree (Y₀ i r) (Y₀ i s) l)
    (h : 0 ≤ R) (u : ∀ r s, delta m B₀₀ r s ≤ R)
    (q : Quiet m k R B₀₀ n Y₀) :
    volume k * mass m (Σₜ n (costs l B₀₀ Y₀)) ≤ num n * (2 * volume l * R) := by
  have x := costsD v l j
  rw [switch x,← sumMul _ (x.integral m),← sumC]
  apply sumLe ((ziC _).mul (x.integral m)) (ziC _)
  intro i a
  rw [costs_swap v l m j i]
  have w : ZR (fun r => delta m B₀₀ r (Y₀ i r)) :=
    fun _ _ _ r => deltaD m v r (j (Num.const _) r)
  exact small_mean w (fun r s y => by
    dsimp only [delta]; rw [f r s y,f _ _ (t i r s y)]) h (fun r => u r _) (q i a)

def widthCost (l d : N M) (B : Real M → Real M → Z M) (p : Real M) :=
  movement d l (fun r => B r p)

theorem width_gap (v : ZRR B₀₀) (f : Grid l B₀₀) (e : baseDelay d ≤ l) (m : N M) :
    width l m B₀₀ ≤ volume l * mass m (widthCost l d B₀₀) := by
  have a := (costsD v l (bankD d 0)).sum (eight M)
  have b := (costsD v l (bankD d 1)).sum (eight M)
  have c := (costsD v l (flickD M)).sum (baseDelay d)
  have w : ZR (widthCost l d B₀₀) := (a.add b).add ((zrC 4).mul c)
  rw [width_swap v,← massMul _ w]
  apply massLe _ (spreadD v l) ((zrC _).mul w)
  intro p
  exact pair_gap e (A₀:=fun r => B₀₀ r p) (fun _ _ _ r => v r (RV.const _))
    (fun r s h => congrFun (f r s h) p)

def weightCount (d : N M) := 16 + 4 * num (baseDelay d)

theorem width_upper (v : ZRR B₀₀) (f : Grid l B₀₀) (e : baseDelay d ≤ l)
    (h : 0 ≤ R) (u : ∀ r s, delta m B₀₀ r s ≤ R)
    (q : ∀ p, p = 0 ∨ p = 1 → Quiet m k R B₀₀ (eight M) (bank d p))
    (w : Quiet m k R B₀₀ (baseDelay d) toggleBit) :
    volume k * width l m B₀₀ ≤
      2 * weightCount d * volume l * volume l * R := by
  have a := (costsD v l (bankD d 0)).sum (eight M)
  have b := (costsD v l (bankD d 1)).sum (eight M)
  have c := (costsD v l (flickD M)).sum (baseDelay d)
  have g := mul_le_mul_of_nonneg_left (width_gap v f e m)
    (show 0 ≤ volume k by have := vol_pos k; grind)
  have o (p) (a : p = 0 ∨ p = 1) := costs_bound v f (bankD d p) (fun _ _ _ t => gate_agree _ _ t) h u (q p a)
  have y := costs_bound v f (flickD M) toggle_flat h u w
  have A := o 0 (.inl rfl)
  have B := o 1 (.inr rfl)
  have E : num (eight M) = 8 := by simp only [eight,four,twice,nadd,n1]; grind
  rw [E] at A B
  have t : volume k * mass m (widthCost l d B₀₀) ≤ 2 * weightCount d * volume l * R := by
    change volume k * mass m (fun p => Σₜ (eight M) (costs l B₀₀ (bank d 0)) p +
      Σₜ (eight M) (costs l B₀₀ (bank d 1)) p +
      4 * Σₜ (baseDelay d) (costs l B₀₀ toggleBit) p) ≤ _
    rw [massAdd _ (a.add b) ((zrC _).mul c),massAdd _ a b,massMul _ c]
    unfold weightCount
    grind
  have := mul_le_mul_of_nonneg_left t (show 0 ≤ volume l by have := vol_pos l; grind)
  grind

end Switch
end IU222FO.Decode
