import IU881TapeConcentration
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus
open IU821FO (Level extend InCyl Cyl cyl_eq own)
variable {β r s : Nat} {u v : N M}
open IU821FO (cylD)
open IU821FO (agreeCyl unword unword_cyl)
variable {objs : N M → M.obj} {meas : M.obj → M.obj}
variable {Φ : N M → Real M → M.obj}
variable {s₁ s₂ s₃ s₄ δ ε : SR M} {Ψ : N M → Real M → M.obj}
variable {J K L₁ L₂ : N M → SR M}
variable {r₁ r₂ : SR M}
variable {Z₁ Z₂ : N M → Real M → M.obj}

theorem roster_bounds (d : NativeFair M μ) (b : IU882.Maps M M.omega (ActualBorel M) F)
    (h : ∀ i, amount M μ (PrefixUnion M F i) ≤ δ) : amount M μ (RosterUnion M F) ≤ δ := by
  apply scale_vanish (δ:=1) zero_le_one
  intro n
  obtain ⟨k,v⟩ := roster_tail_small d b n
  have w := (actualBorel_sigma M).2.2.2 _ b
  have y := prefixUnion_borel b k
  have l : amount M μ (ClopenDiff M (RosterUnion M F) (PrefixUnion M F k)) ≤ density n := by
    rw [amount,← from_order (cutVal_nonnegative _) (step_nonnegative _),
      cv_raw ((raw_add d).unit (borel_diff_two w y))]
    exact v
  rw [amount_split d w y (prefix_sub F k)]
  have := h k
  grind only

def uniformCover (M : Model.{u}) (μ : M.obj) (ε : SR M) (P : Real M → Prop) :=
  ∃ E, M.mem E (ActualBorel M) ∧ 1 ≤ amount M μ E + ε ∧ ∀ x : Real M, M.mem x.v E → P x

theorem cover_lengths (d : NativeFair M μ) {P : N M → Real M → Prop}
    (c : tapeSequence M P) (r : ∀ k, BTest M (P k))
    (f : ∀ n : N M, uniformCover M μ ε (fun x => ∀ i : N M, i < n → P i x)) :
    uniformCover M μ ε (fun x => ∀ i, P i x) := by
  have z : tapeSequence M (fun i x => ¬ P i x) := fun t v => (c t v).neg
  let F := tapeRoster M (fun i x => ¬ P i x)
  obtain ⟨b,t,_⟩ := tape_roster z (fun i => (r i).neg.borel)
  have e := (actualBorel_sigma M).2.2.2 _ b
  have g : amount M μ (RosterUnion M F) ≤ ε := by
    apply roster_bounds d b
    intro n
    obtain ⟨E,p,s,u⟩ := f n
    have a := complement_mass d p
    apply le_trans (amount_order d (prefixUnion_borel b n) ((actualBorel_sigma M).2.2.1 _ p) _)
      (by grind only)
    intro x w
    obtain ⟨q,i,j,l⟩ := (prefixUnion_spec _ _ _).mp w
    obtain ⟨y,rfl⟩ := (IU882.C_spec _).mp q
    rw [t i,tapeSet_real (r i).neg.code] at l
    exact (complement_real E y).mpr (fun m => l (u y m i j))
  refine ⟨_,(actualBorel_sigma M).2.2.1 _ e,by have := complement_mass d e; grind only,?_⟩
  intro x y i
  by_contra a
  apply (complement_real _ _).mp y
  apply (rosterUnion_spec _ _).mpr
  exact ⟨(M.power_spec _ _).mpr x.sub,i,by rw [t i,tapeSet_real (r i).neg.code]; exact a⟩

def coreAt (β m : Nat) (v : N M) (δ : SR M) (u : N M) (x : Real M) :=
  ∀ n, distanceAt d β m v δ u n x ≤ 16 * radius M

theorem common_lengths (ad : AD M) (h : tightCloud d β m v δ ε) (b : ε+ε < 1)
    (g : star (width M m) u) : uniformCover M d.μ ε (coreAt d β m v δ u) := by
  have y : 0 < radius M := density_pos _
  apply cover_lengths (P:=fun i x => distanceAt d β m v δ u i x ≤ 16 * radius M) d.m
    (fun i t => (distanceV d ad β m v u δ i t).le (SV.const _))
    (fun n => (deviations_ok d ad h.1 β m v u n).cut_test _ (by grind only))
  intro n
  exact ⟨_,(near_test d ad h.1 β m v u n).borel,near_large d ad h g n,fun _ e _ j =>
    earlier_close d ad h b g e (.inr j)⟩

def comparableRows (J K : N M → SR M) := ∃ c, ∀ n, metric n J K ≤ c

theorem comparable_symm (p : comparableRows J K) : comparableRows K J := by
  have h : (fun i => distSq (K i) (J i)) = (fun i => distSq (J i) (K i)) := by
    funext i; unfold distSq; grind only
  unfold comparableRows metric at *
  rwa [h]

theorem comparable_join (h : RC J) (g : RC K) (u : RC L₁)
    (p : comparableRows J L₁) (r : comparableRows K L₁) : comparableRows J K := by
  obtain ⟨a,y⟩ := p
  obtain ⟨b,t⟩ := r
  refine ⟨2*(a+b),fun n => ?_⟩
  have := metric_triangle h g u n
  have := y n
  have := t n
  grind only

theorem core_pair (ad : AD M) (h : narrow δ) (p : 0 < δ)
    (e : coreAt d β m v δ u x) (g : coreAt d β m v δ a z) :
    comparableRows (sequenceAt (traceRow d β m u) x) (sequenceAt (traceRow d β m a) z) := by
  have y := (trace_ok d ad β m u).seq x
  have w := (trace_ok d ad β m a).seq z
  obtain ⟨k,r⟩ := density_small (δ:=2) (by grind only) (mul_pos p p)
  refine ⟨period k,fun n => ?_⟩
  have l := e n
  have i := g n
  rw [distance_formula d ad h] at l i
  have t := metric_triangle (y.1.feat δ n) (w.1.feat δ n) (center_seq d ad h β m v n).1 (pow n)
  have j := radius_exact M
  have f := feature_inverse h y w (n:=n) (by grind only)
  have c := mul_le_mul_of_nonneg_left r.le (period_pos k).le
  have o := density_inverse k
  have b := congrArg (fun z : SR M => 2*z) o
  apply (mul_le_mul_iff_right₀ (mul_pos p p)).mp
  grind only
end IU881.Freeze.Block.Fourier
