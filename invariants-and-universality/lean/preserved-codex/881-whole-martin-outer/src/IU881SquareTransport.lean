import IU881MeshTransport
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

theorem ev_unit (p : UnitRail M P) (x : Real M) : inUnit M (P x) := ⟨p.r.cut _,p.b _⟩

theorem inner_lipschitz (h : -1 ≤ s₁) (a : s₁ ≤ 1) (g : -1 ≤ s₂) (b : s₂ ≤ 1)
    (d : 0 ≤ δ) (e : s₁ ≤ s₂ + δ) (f : s₂ ≤ s₁ + δ) :
    s₁*s₁ ≤ s₂*s₂ + 2*δ := by
  have w : s₁*s₁ - s₂*s₂ = (s₁-s₂)*(s₁+s₂) := by grind only
  rcases le_total 0 (s₁+s₂) with u|u
  · have i := mul_le_mul_of_nonneg_right (show s₁-s₂ ≤ δ by grind only) u
    have j := mul_le_mul_of_nonneg_left (show s₁+s₂ ≤ 2 by grind only) d
    grind only
  have i := mul_le_mul_of_nonneg_right (show s₂-s₁ ≤ δ by grind only) (neg_nonneg.mpr u)
  have j := mul_le_mul_of_nonneg_left (show -(s₁+s₂) ≤ 2 by grind only) d
  grind only

theorem square_shift (p : inUnit M X) (q : inUnit M Y) (r : inUnit M F) (s : inUnit M G)
    (d : 0 ≤ δ) (t : 0 ≤ ε)
    (h : cutVal M X ≤ cutVal M F + δ ∧ cutVal M F ≤ cutVal M X + δ)
    (g : cutVal M Y ≤ cutVal M G + ε ∧ cutVal M G ≤ cutVal M Y + ε) :
    cutVal M (squareChange M X Y) ≤ cutVal M (squareChange M F G) + 2 * (δ + ε) := by
  rw [cv_square p q, cv_square r s]
  have a := cv_unit p
  have b := cv_unit q
  have c := cv_unit r
  have e := cv_unit s
  have l := cutVal_nonnegative X
  have k := cutVal_nonnegative Y
  have i := cutVal_nonnegative F
  have j := cutVal_nonnegative G
  apply inner_lipschitz <;> grind only

variable {P' Q' : Real M → M.obj}
theorem err_shift (d : NativeFair M μ) (p : UnitRail M P) (q : UnitRail M Q)
    (r : UnitRail M P') (s : UnitRail M Q') (e : M.mem E (ActualBorel M))
    (h : Near M μ (S n) δ P P') (g : Near M μ (S n) ε Q Q')
    (v : 0 ≤ δ) (w : 0 ≤ ε) :
    tapeErr M μ E P Q ≤ tapeErr M μ E P' Q' + (2*(δ+ε) + density n) := by
  obtain ⟨B,b,f⟩ := h
  obtain ⟨C,c,j⟩ := g
  apply integ_error d (p.change q) (r.change s) e (tiny_pair d b c) (by grind only)
  intro x z
  rw [tapeUnion_spec,not_or] at z
  exact square_shift (ev_unit p x) (ev_unit q x) (ev_unit r x) (ev_unit s x) v w
    (f x z.1) (j x z.2)

theorem mean_shift (d : NativeFair M μ) (p : UnitRail M P) (q : UnitRail M Q)
    (_e : Level l a) (h : Near M μ n (density n) P Q) :
    meanName M μ l a P ≤ meanName M μ l a Q + (2 * period l) * density n := by
  have t : M.mem (inputCell M a) (ActualBorel M) := native_borel_cylinder _ _
  have f := mul_le_mul_of_nonneg_left (h.bound d p q t (step_nonnegative _)) (period_pos l).le
  unfold meanName; grind only

theorem near_mean (d : NativeFair M μ) (p : UnitRail M P) (q : UnitRail M Q)
    (e : Level l a) (h : Near M μ n (density n) P Q) :
    Near M μ n ((2 * period l) * density n)
      (constantRail M (meanName M μ l a P)) (constantRail M (meanName M μ l a Q)) := by
  refine ⟨_,tiny_empty d n,fun x _ => ?_⟩
  rw [constant_value (mean_in_unit d p e).1,constant_value (mean_in_unit d q e).1]
  exact ⟨mean_shift d p q e h,mean_shift d q p e h.swap⟩

theorem finer (n : N M) : density (S n) ≤ density n := by
  have h : density (S n) + density (S n) = density n := by
    unfold density; rw [← embed_add]; exact congrArg embed (NN.ext (mesh_half n))
  have := step_nonnegative (S n)
  grind only

def aligned (M : Model.{u}) (μ : M.obj) (m : Nat) (n : N M)
    (Φ Ψ : N M → Real M → M.obj) :=
  ∀ u, star (width M m) u → Near M μ n (density n) (Φ u) (Ψ u)

theorem tag_approx (d : NativeFair M μ) (h : within m Φ) (β : Nat) (n : N M)
    (p : 0 < width M m) :
    ∃ Ψ k, within m Ψ ∧ resolved β m k Ψ ∧ aligned M μ m n Φ Ψ := by
  have q (u : N M) : ∃ Q, (star (width M m) u → UnitRail M Q ∧ Near M μ n (density n) (Φ u) Q) ∧
      ∃ i : N M, ∀ x y : Real M, Cyl x i = Cyl y i → Q x = Q y := by
    by_cases a : star (width M m) u
    · obtain ⟨Q,f,g,b⟩ := near_local d (h _ a) n
      exact ⟨Q,fun _ => ⟨f,g⟩,b⟩
    exact ⟨fun _ => M.empty,fun t => (a t).elim,0,fun _ _ _ => rfl⟩
  let Ψ := fun u => (q u).choose
  let j := fun u => (q u).choose_spec.2.choose
  have bound (s : Set (N M)) (w : s.Finite) : ∃ i : N M, ∀ u ∈ s, j u ≤ i := by
    induction s,w using Set.Finite.induction_on with
    | empty => exact ⟨0,fun _ t => t.elim⟩
    | @insert a s _ _ ih =>
      obtain ⟨i,b⟩ := ih
      obtain ⟨k,y,z⟩ := two_depths (j a) i
      refine ⟨k,?_⟩
      rintro x (rfl|g)
      · exact y
      exact ll (b _ g) z
  obtain ⟨k,w⟩ := bound _ (tags_finite M m)
  exact ⟨Ψ,k,fun u g => ((q u).choose_spec.1 g).1,
    fun u g x y t => (q u).choose_spec.2.choose_spec x y
      (lower_cell (ll (w u g) (start_grows _ p k)) t),fun u g => ((q u).choose_spec.1 g).2⟩
end IU881.Freeze.Block.Fourier
