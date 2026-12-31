import Directed.BankUpper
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

def exactMass (U : Real M) (k n : N M) :=
  Cap U k n ∧ ∀ j b, stretch b k < stretch n j → ∃ t, Reaches U 0 j b t

/-- At a dyadic limit, choose the predecessor at ties, regardless of
whether any stage attains the full mass. -/
theorem exact_name (h : exactMass U k n) (X : Real M) : IU8111.Named X U := by
  let H (j b : N M) := ¬(¬b = 0 ∧ ¬stretch b k < stretch n j)
  have a : Check (bit X) (fun i => H (lo i) (hi i)) :=
    ((Check.eq ident.right (kon 0)).neg.both
      (Check.lt (shiftPC ident.right (kon k)) (shiftPC (kon n) ident.left)).neg).neg
  have b : Check (bit X) (fun i => H (lo i) (hi i) ∧ ¬H (lo i) (S (hi i))) := by
    refine a.both (((a.pre (ident.left.pair ident.right.succ)).neg).congr ?_)
    intro i
    simp only [lo_cp,hi_cp]
  have u (j l) (p : H j l) : ∃ t, Reaches U 0 j l t := by
    by_cases g : l = 0
    · subst l
      exact ⟨0,by unfold Reaches; rw [zero_stretch]; exact zle _⟩
    exact h.2 j l (not_not.mp fun e => p ⟨g,e⟩)
  have t (j) : ∃ i, H j i ∧ ¬H j (S i) := by
    apply max_index (testRow (T:=H) a j) (fun p => p.1 rfl)
    refine ⟨S (pow j),fun i v => ?_⟩
    obtain ⟨_,g⟩ := u j i v
    exact ltS.mpr (reaches_le g)
  obtain ⟨f,c,z⟩ := choose_check (P:=fun j i => H j i ∧ ¬H j (S i)) b t
  refine ⟨f,c,fun j => ⟨u j _ (z j).1,cap_scale h.1 ?_⟩⟩
  exact (total _ _).resolve_right fun r => (z j).2 (fun g => g.2 r)

def prefixWitness (T₀ : N M → N M → Real M → Prop) (f : Fn M) (k b d c : N M) :=
  firstCap T₀ (IU823FO.tab d f) d c ∧ stretch (S c) k ≤ stretch b d

theorem prefixWitness_of_smaller (d : Stages X T₀) (q : Inside f) (u : bankSpec U T₀ f)
    (v : Cap U m n) (h : stretch n k < stretch i m) :
    prefixWitness T₀ f k i (plus m k) (stretch n k) := by
  constructor
  · apply firstCap_of_cap d q u
    apply cap_scale v
    rw [stretch_assoc,stretch_swap n m k]
    exact refl _
  rw [stretch_assoc]
  exact stretch_mono k (Sle.mpr h)

end Game

end Observation

end Directed
