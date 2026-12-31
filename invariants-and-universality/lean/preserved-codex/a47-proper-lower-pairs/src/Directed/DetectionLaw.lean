import Directed.DetectionPanel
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

theorem priced_full (ad : AD M) (s : MapD σ) (h : Inside f) (a : priced σ f) :
    law σ (rejects f) :=
  summable_avoid (L:=fun i x => Shift.panel (f i) (σ x)) ad
    (fun i x => panelD ((FnV.fixed h).call i) (s x)) (fun i => cheaper (a i) (leP _ _))

theorem gain_feasible (ad : AD M) (d : Probe X ρ T₀) (r : Region M E) (s : MapD σ)
    (v : law σ E₁) (u : ∀ V, E V → ∃ Z, ρ V Z ∧ protectedAt X σ Z ∧ ¬E₁ Z)
    (z : ¬Thin E k) (q : Computes (bit X) f)
    (a : ∀ i, feeThreshold T₀ σ (S (S (S k))) n i (f i)) :
    feasible T₀ σ (S (S (S k))) (S n) := by
  let L₀ i := feeHit T₀ i (f i)
  let G Z := E₁ Z ∧ rejects (fun i => lo (f i)) Z
  let B₀ V := E V ∨ frequent T₀ f V
  have p : priced σ (fun i => lo (f i)) := fun i => (a i).1
  have y : law σ G := AE.both v (priced_full ad s q.left.1 p)
  have b : Region M B₀ := fun x => (r x).or (frequentR d.code q.1 x)
  have e (V) (h : B₀ V) : ∃ Z, ρ V Z ∧ ¬ G Z := by
    rcases h with l|l
    · obtain ⟨Z,w,_,c⟩ := u V l
      exact ⟨Z,w,fun c₁ => c c₁.1⟩
    obtain ⟨Z,w,c⟩ := d.limit V f l
    exact ⟨Z,w,fun c₁ => c c₁.2⟩
  have j (V) (l : E V) (h : frequent T₀ f V) : False := by
    obtain ⟨Z,w,c,_⟩ := u V l
    obtain ⟨Y,v₁,t⟩ := d.limit V f h
    rw [d.unique V Y Z v₁ w] at t
    exact t (c _ q.left p)
  let m := S (S (S (S k)))
  obtain ⟨i,l⟩ := recur_tail (L:=L₀) ad (frequentD d.code q.1) m
  intro t
  obtain ⟨w,g,c⟩ := probe_budget ad d b s y e m t
  refine ⟨w,g,detection_step (stagesRegion d.code _ _) (stagesRegion d.code _ _)
    (d.code.localAt _ _) (d.code.localAt _ _) (a i).2 z ?_ ?_ ?_⟩
  · exact (cheaper l (b:=S (S k)) (le_of_lt (IU823FO.trans (next _) (next _)))).sub
      fun _ h => ⟨h.2,j _ h.1⟩
  · exact (cheaper c (b:=S (S k)) (le_of_lt (IU823FO.trans (next _) (next _)))).sub
      fun _ h => ⟨Or.inl h.1,h.2⟩
  apply (l.either c).sub
  exact fun _ h => or_iff_not_imp_right.mpr fun r =>
    ⟨h.1,fun v => r ⟨Or.inr v,h.2⟩⟩

/-- The positive set is fixed before choosing the maximal attainable
finite threshold. No numerical mass of a singular carrier is given. -/
theorem detect_protected (ad : AD M) (d : Probe X ρ T₀) (r : Region M E) (s : MapD σ)
    (c : feePC X σ) (v : law σ E₁)
    (u : ∀ V, E V → ∃ Z, ρ V Z ∧ protectedAt X σ Z ∧ ¬E₁ Z) (k : N M) : Thin E k := by
  obtain ⟨_,_,q,p,g⟩ := access_max d.code s c (S (S (S k)))
  exact byContradiction fun z => g (gain_feasible ad d r s v u z q p)

end Game

end Observation

end Directed
