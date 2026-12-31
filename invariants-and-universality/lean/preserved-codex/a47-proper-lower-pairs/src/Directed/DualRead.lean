import Directed.DualStamps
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

def marked (R X : Real M) (i : N M) := ∃ m, stamp R (Cyl X m) i 1

def resultBit (R X : Real M) (i : N M) := if marked R X i then (1 : N M) else 0

def readLimit (R X : Real M) := tape (resultBit R X)

theorem resultD (R : Real M) (u : RV A x) : FnV A (fun z => resultBit R (x z)) := by
  have v : D A.up (fun z => marked R (x z.1) (asN M z.2)) := by
    apply D.exN
    exact (bitD (RV.const R) ((cylD u.up.up (Num.norm (V.last A.up))).cp
      ((Num.norm (V.last A)).up.cp (Num.const 1)))).eq (Num.const _)
  exact Num.cond v (Num.const 1) (Num.const 0)

theorem readLimitD (R : Real M) : MapD (readLimit R) := fun x => (resultD R x).tape

theorem read_mark (d : FamilyD M H₁) (h : limitOf R H₁)
    (p : stamp R (Cyl X m) i (bit Y i)) : bit (readLimit R X) i = bit Y i := by
  have u : Inside (resultBit R X) := (resultD R (RV.const (A:=base M) X)).internal M.empty
  rw [readLimit,u.bit_tape]
  rcases bit_cases Y i with e|e <;> rw [e] at p ⊢
  · have q : ¬marked R X i := by
      rintro ⟨l,g⟩
      exact nz (stamp_unique d h g p)
    simp [resultBit,q,IU823FO.bool]
  have q : marked R X i := ⟨m,p⟩
  simp [resultBit,q,IU823FO.bool,nz]

theorem name_agree (d : FamilyD M H₁) (h : limitOf R H₁)
    (e : Agree R (names H₁ j) (S (cp w (cp k 1))))
    (r : Cyl X m < w) (p : ¬crossing (H₁ j) k m X) :
    Agree (readLimit R X) (H₁ j X) k := by
  intro i l
  have b : bit (H₁ j X) i ≤ 1 := by
    rcases bit_cases (H₁ j X) i with q|q <;> rw [q]
    · exact zle _
    · exact refl _
  apply read_mark (m:=m) d h
  rw [stamp,e _ (ltS.mpr (cpMono (le_of_lt r) (cpMono (le_of_lt l) b)))]
  apply (stamp_names d).mpr
  intro y t
  have a : Cyl y m = Cyl X m := by simpa only [Cyl,lo_tab] using t
  exact (stable_rank p a.symm _ l).symm

end Game

end Observation

end Directed
