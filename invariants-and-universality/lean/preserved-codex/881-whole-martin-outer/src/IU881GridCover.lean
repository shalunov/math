import IU881GridPacking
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

variable {J : N M → FC M} {r s : Nat}

def mate (s : Nat) := if s = 0 then 1 else 0

theorem mate_lt (p : 2 ≤ m) (s : Nat) : mate s < m := by
  unfold mate; split <;> omega
theorem mate_ne (s : Nat) : mate s ≠ s := by unfold mate; split <;> omega

def translationCharge (k : N M) (s : Nat) (J : N M → FC M) (x : N M) :=
  defect k (axis s x) * sq (J x)

def axisCharge (k : N M) (s : Nat) (J : N M → FC M) (x : N M) :=
  sectorWeight k (mate s) s J x + 128 * translationCharge k s J x

theorem transChargeC (k : N M) (s : Nat) (h : Coded J) : RC (translationCharge k s J) :=
  fun _ _ _ u => (((CV.const _).sub (waveV (Num.const _) (axisV _ u))).square).mul (h u).square
theorem axisChargeC (k : N M) (s : Nat) (h : Coded J) : RC (axisCharge k s J) :=
  (sectorC h _ _ _).add ((RC.const _).mul (transChargeC k s h))

theorem translation_nn (k : N M) (s : Nat) (J : N M → FC M) (a : N M) :
    0 ≤ translationCharge k s J a := mul_nonneg (sq_nonnegative _) (sq_nonnegative _)
theorem axis_nn (k : N M) (s : Nat) (J : N M → FC M) (a : N M) :
    0 ≤ axisCharge k s J a := by
  have := translation_nn k s J a
  have := sector_nonneg k (mate s) s J a
  unfold axisCharge; grind only

theorem axis_capture (h : grid m k a) (u : s < m) (z : 0 < mag (coord k s a))
    (e : mag (coord k (mate s) a) ≤ mag (coord k s a)) (J : N M → FC M) :
    sq (J a) ≤ axisCharge k s J a := by
  by_cases w : smallFreq k (axis s a)
  · have g : wedge k (mate s) s a := by
      refine ⟨z,?_,e⟩
      unfold smallFreq at w
      unfold mag coord; split <;> grind only
    have := translation_nn k s J a
    rw [axisCharge,sectorWeight,ite_eq_left g]; grind only
  have p := translation_away (axis_mem h u) w
  have l := mul_le_mul_of_nonneg_right p (sq_nonnegative (J a))
  have := sector_nonneg k (mate s) s J a
  unfold axisCharge translationCharge; grind only

theorem dominant (f : Nat → SR M) (m : Nat) (h : 0 < m) :
    ∃ j, j < m ∧ ∀ i, i < m → f i ≤ f j := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases z : m = 0
    · subst m; exact ⟨0,h,fun i b => by rw [show i=0 by omega]⟩
    obtain ⟨j,p,t⟩ := ih (by omega)
    rcases le_total (f j) (f m) with a|a
    · refine ⟨m,by omega,fun i b => ?_⟩
      by_cases v : i=m
      · rw [v]
      exact (t i (by omega)).trans a
    refine ⟨j,by omega,fun i b => ?_⟩
    by_cases v : i=m
    · rwa [v]
    exact t i (by omega)

theorem grid_cover (p : 2 ≤ m) (h : grid m k a) (J : N M → FC M) :
    ∃ s, s < m ∧ awake m J a ≤ axisCharge k s J a := by
  by_cases y : a = origin M m
  · exact ⟨0,by omega,by rw [awake,ite_eq_left y]; exact axis_nn _ _ _ _⟩
  obtain ⟨r,t,z⟩ := nonzero_coord h y
  obtain ⟨s,u,g⟩ := dominant (fun j => mag (coord k j a)) m (by omega)
  exact ⟨s,u,by rw [awake,ite_eq_right y]; exact axis_capture h u (z.trans_le (g r t)) (g _ (mate_lt p _)) J⟩

def four (i j : Nat) (F : Nat → SR M) := F 0 + F 1 + F i + F j

theorem four_cover (p : 2 ≤ m) (i j : Nat)
    (c : ∀ s, s < m → s = 0 ∨ s = 1 ∨ s = i ∨ s = j)
    (h : Coded J) (k : N M) :
    spectralMass m k J ≤ four i j (fun s => totalMass m k (axisCharge k s J)) := by
  have g := fun s => axisChargeC k s h
  have l := (g 0).add (g 1)
  have b := l.add (g i)
  unfold four
  rw [← total_add (g 0) (g 1),← total_add l (g i),← total_add b (g j)]
  apply total_mono (awakeC h m) (b.add (g j))
  intro a e
  obtain ⟨s,z,w⟩ := grid_cover p e J
  have := axis_nn k 0 J a
  have := axis_nn k 1 J a
  have := axis_nn k i J a
  have := axis_nn k j J a
  have := c s z
  grind only

def spectralBill (m : Nat) (k : N M) (p : 2 ≤ m) (J : N M → FC M)
    (s : Nat) (q : s < m) :=
  1280 * totalMass m k (translationCharge k s J) +
    shearCost M * variation ((shearPerm k (mate_lt p s) q (mate_ne s)).turn 2) J

theorem one_bill (p : 2 ≤ m) (q : s < m) (h : Coded J) (k : N M) :
    40 * totalMass m k (axisCharge k s J) ≤
      9 * spectralMass m k J + 4 * spectralBill m k p J s q := by
  have x := packed (mate_lt p s) q (mate_ne s) h k
  have v := mul_nonneg (shearCost_nonneg M)
    (distance_nonnegative h (h.comp ((shearPerm k (mate_lt p s) q (mate_ne s)).turn 2).fr) m k)
  change 0 ≤ shearCost M * variation ((shearPerm k (mate_lt p s) q (mate_ne s)).turn 2) J at v
  unfold spectralBill axisCharge
  rw [total_add (sectorC h _ _ _) ((RC.const _).mul (transChargeC k s h)),
    total_scale _ (transChargeC k s h)]
  unfold sectorMass at x
  grind only

theorem spectral_estimate {i' j' : Nat} (p : 2 ≤ m) (h : Coded J) (k : N M)
    (u : i' < m) (v : j' < m) (c : ∀ s, s < m → s = 0 ∨ s = 1 ∨ s = i' ∨ s = j') :
    spectralMass m k J ≤ spectralBill m k p J 0 (by omega) +
      spectralBill m k p J 1 (by omega) + spectralBill m k p J i' u +
      spectralBill m k p J j' v := by
  have t := four_cover p i' j' c h k
  unfold four at t
  have := one_bill p (s:=0) (by omega) h k
  have := one_bill p (s:=1) (by omega) h k
  have := one_bill p u h k
  have := one_bill p v h k
  grind only
end IU881.Freeze.Block.Fourier
