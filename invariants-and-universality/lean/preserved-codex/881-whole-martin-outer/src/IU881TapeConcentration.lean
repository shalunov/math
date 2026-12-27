import IU881VectorCenter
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

theorem BorelEvent (d : NativeFair M μ) (e : M.mem E (ActualBorel M)) (x : 0 < amount M μ E) :
    ∃ z : Real M, M.mem z.v E := by
  by_contra h
  have v : E = M.empty := eqSub (fun _ p => by
    obtain ⟨z,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp e).1 _ p)
    exact (h ⟨z,p⟩).elim) (subNil _)
  rw [v,amount_empty d] at x
  exact lt_irrefl _ x

theorem meet_large (d : NativeFair M μ) (e : M.mem E (ActualBorel M)) (b : M.mem B (ActualBorel M))
    (v : 1 < amount M μ E + amount M μ B) : ∃ x : Real M, M.mem x.v E ∧ M.mem x.v B := by
  have u := borel_meet e b
  have w : M.sub (TapeMeet M E B) E := fun _ h => ((tapeMeet_spec _ _ _).mp h).1
  have t : M.sub (ClopenDiff M E (TapeMeet M E B)) (ClopenDiff M (IU882.C M) B) := by
    intro z h
    rw [clopenDiff_spec,tapeMeet_spec] at h
    exact (clopenDiff_spec _ _ _).mpr ⟨((actualBorel_spec _).mp e).1 _ h.1,fun q => h.2 ⟨h.1,q⟩⟩
  have c := amount_order d (borel_diff_two e u) ((actualBorel_sigma _).2.2.1 _ b) t
  have y := amount_split d e u w
  have p := amount_split d (actualBorel_sigma _).2.1 b ((actualBorel_spec _).mp b).1
  rw [amount_top d] at p
  obtain ⟨x,g⟩ := BorelEvent d u (by grind only)
  exact ⟨x,(tapeMeet_spec _ _ _).mp g⟩

theorem complement_mass (d : NativeFair M μ) (e : M.mem E (ActualBorel M)) :
    amount M μ (ClopenDiff M (IU882.C M) E) + amount M μ E = 1 :=
  (amount_split d (actualBorel_sigma _).2.1 e ((actualBorel_spec _).mp e).1).symm.trans (amount_top d)

theorem complement_real (E : M.obj) (x : Real M) :
    M.mem x.v (ClopenDiff M (IU882.C M) E) ↔ ¬ M.mem x.v E := by
  rw [clopenDiff_spec]
  exact and_iff_right ((M.power_spec _ _).mpr x.sub)

theorem finite_markov (d : NativeFair M μ) (h : Process M Z₁) (t : 0 ≤ δ)
    (k : N M) (e : M.mem E (ActualBorel M))
    (y : ∀ x : Real M, M.mem x.v E → δ ≤ fold k (sequenceAt Z₁ x)) :
    δ * amount M μ E ≤ fold k (means M μ (IU882.C M) Z₁) := by
  have z := (fold_between (n:=k) d h e t (ord_nonneg k) (fun x p =>
    ⟨y x p,fold_bounded (h.seq x) k⟩)).1
  exact z.trans (fold_mono (h.meansC _ _) (h.meansC _ _)
    (fun i _ => means_order d h e (actualBorel_sigma _).2.1 ((actualBorel_spec _).mp e).1 i))

def radius (M : Model.{u}) := density (width M 6)
theorem radius_exact (M : Model.{u}) : 64 * radius M = 1 := by
  have t := density_inverse (width M 6)
  have u : period (width M 6) = 64 := by
    have e : period (0 : N M) = 1 := by rw [period,pow_zero,ord_one]
    change period (S (S (S (S (S (S 0)))))) = _
    simp only [period_next,e]; grind only
  rw [u] at t; exact t

def tightCloud (β m : Nat) (v : N M) (δ ε : SR M) :=
  narrow δ ∧ ∀ u, star (width M m) u → ∀ n, fold (pow n) (lossMean d β m v δ u n) ≤ radius M * ε
def nearAt (β m : Nat) (v : N M) (δ : SR M) (u n : N M) :=
  tapeSet M (fun x => distanceAt d β m v δ u n x ≤ radius M)

theorem near_test (ad : AD M) (t : narrow δ) (β m : Nat) (v u n : N M) :
    BTest M (fun x => distanceAt d β m v δ u n x ≤ radius M) :=
  (deviations_ok d ad t β m v u n).cut_test _ (step_nonnegative _)

theorem near_spec (ad : AD M) (t : narrow δ) (β m : Nat) (v u n : N M) (x : Real M) :
    M.mem x.v (nearAt d β m v δ u n) ↔ distanceAt d β m v δ u n x ≤ radius M :=
  tapeSet_real (near_test d ad t β m v u n).code x

theorem near_large (ad : AD M) (h : tightCloud d β m v δ ε) (g : star (width M m) u) (n : N M) :
    1 ≤ amount M d.μ (nearAt d β m v δ u n) + ε := by
  have y : M.mem (nearAt d β m v δ u n) (ActualBorel M) := (near_test d ad h.1 β m v u n).borel
  have b : 0 < radius M := density_pos _
  have t := finite_markov d.m (deviations_ok d ad h.1 β m v u n) b.le (pow n)
    ((actualBorel_sigma M).2.2.1 _ y) (fun x z => le_of_not_ge (fun e =>
      (complement_real _ x).mp z ((near_spec d ad h.1 β m v u n x).mpr e)))
  have e := (mul_le_mul_iff_right₀ b).mp (t.trans (h.2 u g n))
  have f := complement_mass d.m y
  grind only

theorem earlier_close (ad : AD M) (h : tightCloud d β m v δ ε) (b : ε+ε < 1)
    (g : star (width M m) u) (e : M.mem x.v (nearAt d β m v δ u k)) (r : n ≤ k) :
    distanceAt d β m v δ u n x ≤ 16 * radius M := by
  have a := near_large d ad h g k
  have c := near_large d ad h g n
  have q (j) : M.mem (nearAt d β m v δ u j) (ActualBorel M) := (near_test d ad h.1 β m v u j).borel
  obtain ⟨y,j,l⟩ := meet_large d.m (q k) (q n) (by grind only)
  have i (w : Real M) (a : N M) (v' : M.mem w.v (nearAt d β m v δ u a)) :=
    (distance_formula d ad h.1 β m v u a w).symm.le.trans ((near_spec d ad h.1 _ _ _ _ _ _).mp v')
  have z := trace_ok d ad β m u
  have p := metric_triangle ((z.seq x).1.feat δ k) ((z.seq y).1.feat δ k)
    (center_seq d ad h.1 β m v k).1 (pow k)
  have t := feature_monotone h.1 (z.seq x) (z.seq y) r
  have s := metric_triangle ((z.seq x).1.feat δ n) (center_seq d ad h.1 β m v n).1
    ((z.seq y).1.feat δ n) (pow n)
  have flip {J K : N M → SR M} (n : N M) : metric n J K = metric n K J := by
    unfold metric; apply congrArg (fold n); funext i; unfold distSq; grind only
  rw [flip (J:=centerAt d β m v δ n) (pow n)] at s
  have v₁ := i x k e
  have v₂ := i y k j
  have v₃ := i y n l
  have z₁ : 0 < radius M := density_pos _
  rw [distance_formula d ad h.1]
  grind only
end IU881.Freeze.Block.Fourier
