import Directed.PriceCharts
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

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900
open LeastPredecessor.Internal IU8114.Finite FirstJump.Minima.Internal _root_.Edge
variable {T₀ : N M → N M → Real M → Prop}
variable {ρ : Real M → Real M → Prop}
variable {φ ψ : Real M → Real M}

def listed (C : Real M) (i w : N M) (R : Real M) :=
  Mark C i w ∧ Agree R (sample w) (lo w)

theorem listed_open : OpenAt C i R ↔ ∃ w, listed C i w R := by
  constructor
  · rintro ⟨w,p,g⟩
    exact ⟨w,p,g.same (sample_mem w)⟩
  rintro ⟨w,p,g⟩
  exact ⟨w,p,fun j h => (g _ h).trans (sample_mem _ _ h)⟩

theorem listedPC {Z₁ : N M → Real M} (c : TLe C X)
    (a : Computes (bit X) f) (b : Computes (bit X) g₁)
    (u : LeastPredecessor.Internal.Digits X Z₁) :
    Check (bit X) (fun i => listed C (f i) (g₁ i) (Z₁ i)) := by
  apply Check.both _ (agreePC u (Digits.word b) b.left)
  exact (Check.eq (Computes.ap c (a.pair b)) (kon 1)).congr fun _ => bit_one

def priceAt (μ : Real M → Real M → Real M) (R C : Real M) :=
  ∀ i, taggedFee μ i R ↔ OpenAt C i R

theorem price_affirm (p : priceAt μ R C) (i w : N M) :
    feeOK (μ R) i w ↔ OpenAt C (cp (cp i w) 1) R := by
  simpa only [taggedFee,lo_cp,hi_cp,iff_true] using p (cp (cp i w) 1)

theorem price_decidable (p : priceAt μ R C) (c : TLe C X) (r : TLe R X) :
    feePC X (μ R) := by
  let H i w := listed C (cp i (lo w)) (hi w) R
  have a : Check (bit X) (fun i => H (lo i) (hi i)) :=
    listedPC c (ident.left.pair ident.right.left) ident.right.right (Digits.fixed r)
  have h (i) : ∃ w, H i w := by
    let n : N M := if feeOK (μ R) (lo i) (hi i) then 1 else 0
    have g : taggedFee μ (cp i n) R := by
      simp only [taggedFee,lo_cp,hi_cp]
      by_cases t : feeOK (μ R) (lo i) (hi i) <;> simp [n,t,Ne.symm nz]
    obtain ⟨w,z⟩ := listed_open.mp ((p _).mp g)
    exact ⟨cp n w,by simpa only [H,lo_cp,hi_cp]⟩
  obtain ⟨f,v,b⟩ := choose_check (P:=H) a h
  apply (Check.eq v.left (kon 1)).congr
  intro i
  have z := (p _).mpr (listed_open.mpr ⟨_,b i⟩)
  simpa only [taggedFee,lo_cp,hi_cp] using z.symm

end Game

end Observation

end Directed
