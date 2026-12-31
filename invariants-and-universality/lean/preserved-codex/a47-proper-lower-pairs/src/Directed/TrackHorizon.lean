import Directed.TrackRegular
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {P₁ P₂ P₃ P₄ : Track M} {j₁ j₂ j₃ j₄ : N M}

theorem live_sub (t : Live P₁ j n) (l : m ≤ n) : Live P₁ j m :=
  fun i p => t i (tll p l)

theorem totalD (P Q : Track M) (j l : N M) (r : Num A p) :
    Num A (fun w => totalBill P Q j l (p w)) := by
  let i := Num.norm (V.last A)
  apply sigmaD (F:=fun w => bill P Q j l (pow (p w))) r
  exact chargeAtD (P.numD (Num.const _) i) (P.denD (Num.const _) i)
    (Q.numD (Num.const _) i) (Q.denD (Num.const _) i) (stretchD (Num.const _) r.up)

theorem horizon_increases (p : Live P₁ j₁ n) (q : Live P₂ j₂ n)
    (l : m ≤ n) (w : α * pow m < totalBill P₁ P₂ j₁ j₂ m) :
    α * pow n < totalBill P₁ P₂ j₁ j₂ n := by
  obtain ⟨k,s⟩ := apart l
  have y (d : N M) : plus m d ≤ n →
      α * pow (plus m d) < totalBill P₁ P₂ j₁ j₂ (plus m d) := by
    apply IU823FO.D.ind (r:=fun d => plus m d ≤ n →
      α * pow (plus m d) < totalBill P₁ P₂ j₁ j₂ (plus m d)) _ _ _ d
    · let t := (Num.const m).add (Num.norm (V.root M))
      exact (t.le (Num.const n)).imp ((timesD (Num.const α) (stretchD (Num.const 1) t)).lt
        (totalD P₁ P₂ j₁ j₂ t))
    · rw [p0];exact fun _ => w
    intro i ih
    rw [ps]
    intro h
    have v := ll (le_of_lt (next _)) h
    rw [double_power,show α*(2*pow (plus m i)) = 2*(α*pow (plus m i)) by grind]
    exact tll (mul_llt (show 0 < (2:N M) from ltS.mpr (zle _)) (ih v))
      (total_increases (live_sub p v) (live_sub q v))
  exact s.symm ▸ y k (Or.inl s.symm)

end Predictor

end Directed
