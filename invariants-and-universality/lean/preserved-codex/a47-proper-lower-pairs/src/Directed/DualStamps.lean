import Directed.DualThin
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
variable {H₁ : N M → Real M → Real M}

def declared (σ : Real M → Real M) (w i b : N M) :=
  ∀ x, Cyl x (lo w) = w → bit (σ x) i = b

def label (H₁ : N M → Real M → Real M) (j z : N M) :=
  if declared (H₁ j) (lo z) (lo (hi z)) (hi (hi z)) then (1 : N M) else 0

def names (H₁ : N M → Real M → Real M) (j : N M) := tape (label H₁ j)

def stamp (R : Real M) (w i b : N M) := bit R (cp w (cp i b)) = 1

theorem labelD (d : FamilyD M H₁) : GridFamily (label H₁) := by
  intro Γ A s j
  let z := Num.norm (V.last A)
  have v : D A.up (fun y => declared (H₁ (s y.1)) (lo (asN M y.2))
      (lo (hi (asN M y.2))) (hi (hi (asN M y.2)))) := by
    apply D.allR
    let x := RV.view (V.last A.up)
    exact ((cylD x z.lo.lo.up).eq z.lo.up).imp
      ((bitD (d j.up.up x) z.hi.lo.up).eq z.hi.hi.up)
  exact Num.cond v (Num.const 1) (Num.const 0)

theorem stamp_names (d : FamilyD M H₁) :
    stamp (names H₁ j) w i b₁ ↔ declared (H₁ j) w i b₁ := by
  have h : Inside (label H₁ j) := (labelD d (Num.const (A:=base M) j)).internal M.empty
  unfold stamp names
  rw [h.bit_tape]
  simp only [label,lo_cp,hi_cp]
  split <;> simp [*, IU823FO.bool, nz, Ne.symm nz]

def limitOf (R : Real M) (H₁ : N M → Real M → Real M) :=
  ∀ i n, ∃ k, n ≤ k ∧ Agree R (names H₁ k) i

theorem stamp_unique (d : FamilyD M H₁) (h : limitOf R H₁)
    (p : stamp R (Cyl X m) i b₁) (q : stamp R (Cyl X n) i c₁) : b₁ = c₁ := by
  let a := cp (Cyl X m) (cp i b₁)
  let b := cp (Cyl X n) (cp i c₁)
  obtain ⟨j,_,t⟩ := h (S (plus a b)) 0
  have u := (stamp_names (j:=j) (w:=Cyl X m) (i:=i) (b₁:=b₁) d).mp
    ((t _ (ltS.mpr (leP a b))).symm.trans p)
  have v := (stamp_names (j:=j) (w:=Cyl X n) (i:=i) (b₁:=c₁) d).mp
    ((t _ (ltS.mpr (leQ a b))).symm.trans q)
  exact (u X (by simp only [Cyl,lo_tab])).symm.trans (v X (by simp only [Cyl,lo_tab]))

end Game

end Observation

end Directed
