import Directed.DualHorizon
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

/-- Any internally finite table of choices can be drawn with one
ticket per binary word, including nonstandard m. -/
theorem tickets (h : Inside f) (m : N M) :
    ∃ p, lo p = m ∧ ∀ x, draw p x = f (rank x m) := by
  obtain ⟨b,v⟩ := (level_count m).bounded
  let g := fun w => f (number m w)
  have a : Inside g := graph_exists
    ((FnV.fixed h).call ((FnV.fixed (number_in m)).call (Num.norm (V.root M))))
  refine ⟨cp m (IU823FO.tab b g),lo_cp _ _,fun x => ?_⟩
  rw [draw,lo_cp,hi_cp,look_tab a (v _ ⟨x,rfl⟩)]
  exact congrArg f (number_cyl _ _)

theorem tickets_lost (h : Inside f) (y : Real M)
    (z : ∀ x, draw t x = f (rank x m)) :
    size (misses t y) m ≤ freq f (pow m) y := by
  have a : LocalPred M (lost f y) := fun i => lostD (FnV.fixed h) (RV.const _) i
  rw [freq,Energy.tally_eq]
  apply (size_card (missesR t y) m).le (tally_card a _) (number_in _)
  · rintro _ ⟨x,rfl,g⟩
    rw [number_cyl]
    rw [misses,z] at g
    exact ⟨g,rank_bound _ _⟩
  rintro _ _ ⟨x,rfl,_⟩ ⟨y,rfl,_⟩ e
  exact number_inj _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ e

theorem gap_at (h : Inside f) (c : ∀ i, cheap n k (shares f i k) (f i)) (b : ∀ i, f i < k)
    (Y : Real M) :
    stretch (freq f (pow (playLength k n)) Y) (S (S n)) < pow (playLength k n) := by
  let j := rank Y k
  have l : j < pow k := rank_bound _ _
  have e : Agree (atom k j) Y k :=
    agreeCyl (by rw [rank_inj (atom_rank l : rank (atom k j) k = rank Y k)];exact own _ _)
  have o : lost f Y = lost f (atom k j) := by
    funext i
    have w : Agree (atom k j) Y (lo (f i)) := fun _ v =>
      e _ (tll v (ll (lo_le _) (le_of_lt (b i))))
    unfold lost Shift.panel
    rw [cyl_eq w]
  have a := short_freq h c l
  have v : freq f (pow (playLength k n)) Y = freq f (pow (playLength k n)) (atom k j) := by
    unfold freq
    rw [o]
  rwa [v]

def blocked (U : N M → Prop) (n : N M) :=
  ∀ p, legal n p → ∃ t, offered p t ∧ ¬U t

/-- A finite dual vector with a strict margin for dyadic rounding. -/
theorem finite_vector (a : LocalPred M U₀) (z : blocked U₀ n) (k : N M) :
    ∃ g, Inside g ∧ 0 < sigma (pow k) g ∧
      ∀ t, U₀ t → t < k → ¬cheap n k g t := by
  apply byContradiction
  intro p
  have w (g) (h : Inside g) (l : 0 < sigma (pow k) g) :
      ∃ t, U₀ t ∧ t < k ∧ cheap n k g t :=
    byContradiction fun y => p ⟨g,h,l,fun t q b v => y ⟨t,q,b,v⟩⟩
  let f := purchases U₀ n k
  have h := purchases_in a n k
  obtain ⟨t,b,c⟩ := tickets h (playLength k n)
  have r : legal n t := by
    intro Y
    rw [b]
    exact llt (stretch_mono _ (tickets_lost h Y c))
      (gap_at h (fun i => (bought a w i).2.2) (fun i => (bought a w i).2.1) Y)
  obtain ⟨_,⟨X,rfl⟩,d⟩ := z _ r
  rw [c] at d
  exact d (bought a w _).1

end Game

end Observation

end Directed
