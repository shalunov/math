import IU881VectorBound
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

theorem choose_tag (w : 0 < width M m) : ∃ v, star (width M m) v := by
  have y : ∃ x : Real M, bit x 0 = 1 := by
    rcases two_bits (zeroTape M) 0 with u|u
    · exact ⟨orbitFlip 0 (zeroTape M),by rw [orbitFlip_bit,ite_eq_left rfl,ite_eq_left u]⟩
    exact ⟨_,u⟩
  obtain ⟨x,h⟩ := y
  exact ⟨Cyl x _,⟨x,rfl⟩,0,w,(look_tab (bitIn x) w).trans h⟩

def firstPrefix (M : Model.{u}) (β : Nat) := Cyl (zeroTape M) (width M β)

def centerAt (β m : Nat) (v : N M) (δ : SR M) (n i : N M) :=
  meanName M d.μ (width M β) (firstPrefix M β) (observedVector d β m δ n i v)

theorem centerAtV (ad : AD M) (β m : Nat) (v : N M) (δ : SR M) (a : Num A i) (b : Num A j) :
    SV A (fun t => centerAt d β m v δ (i t) (j t)) := by
  have q := trace_ok d ad β m v
  exact (SV.const _).mul (cutValV (railIntegralV
    (H:=fun t => component δ (traceRow d β m v) (i t) (j t)) d.μ (V.const _)
    (componentV q δ a.up.up.up b.up.up.up (RV.view (V.last _)))))

theorem center_seq (ad : AD M) (t : narrow δ) (β m : Nat) (v n : N M) :
    boundedSeq (centerAt d β m v δ n) :=
  ⟨fun _ _ _ i => centerAtV d ad _ _ _ _ (Num.const _) i,fun _ =>
    mean_in_unit d.m (comp_unit (trace_ok d ad β m v) t n _) (show Level _ (firstPrefix M β) from ⟨_,rfl⟩)⟩

def deviations (β m : Nat) (v : N M) (δ : SR M) (u n : N M) :=
  changeSeq (component δ (traceRow d β m u) n) (fun i => constantRail M (centerAt d β m v δ n i))

theorem deviations_ok (ad : AD M) (t : narrow δ) (β m : Nat) (v u n : N M) :
    Process M (deviations d β m v δ u n) :=
  (component_process (trace_ok d ad β m u) t n).changed (Process.fixed (center_seq d ad t β m v n))

def distanceAt (β m : Nat) (v : N M) (δ : SR M) (u n : N M) (x : Real M) :=
  fold (pow n) (sequenceAt (deviations d β m v δ u n) x)

theorem distance_formula (ad : AD M) (t : narrow δ) (β m : Nat) (v u n : N M) (x : Real M) :
    distanceAt d β m v δ u n x =
    metric (pow n) (feature δ (sequenceAt (traceRow d β m u) x) n) (centerAt d β m v δ n) := by
  have c := center_seq d ad t β m v n
  have h := trace_ok d ad β m u
  have e : sequenceAt (fun i => constantRail M (centerAt d β m v δ n i)) x =
      centerAt d β m v δ n := funext fun i => constant_value (c.2 i).1 x
  rw [distanceAt,deviations,metric_fold (component_process h t n) (Process.fixed c),e,component_value h t]

theorem distanceV (ad : AD M) (β m : Nat) (v u : N M) (δ : SR M) (a : Num A i) (b : RV A y) :
    SV A (fun t => distanceAt d β m v δ u (i t) (y t)) := by
  apply foldV (H:=fun t => sequenceAt (deviations d β m v δ u (i t)) (y t)) (dyadicV a)
  have z := Num.norm (V.last A)
  exact cutValV (square_change_V (componentV (trace_ok d ad β m u) δ a.up z b.up)
    (centerAtV d ad β m v δ a.up z).pos)

def lossMean (β m : Nat) (v : N M) (δ : SR M) (u n : N M) :=
  means M d.μ (IU882.C M) (deviations d β m v δ u n)
def multiplier (M : Model.{u}) (β m : Nat) := period (width M β) * spectralConstant M β m
theorem multiplier_pos (M : Model.{u}) (β m : Nat) : 0 < multiplier M β m :=
  mul_pos (period_pos _) (constant_pos _ _ _)

theorem coordinate_bound (ad : AD M) (t : narrow δ) (h : systemGap d β m)
    (p : star (width M m) u) (g : star (width M m) v) (n i : N M) :
    lossMean d β m v δ u n i ≤ 0 ∨ ∃ e ∈ arrows M β m,
      lossMean d β m v δ u n i ≤ multiplier M β m * edgeRow d δ n e i := by
  let Φ := observedVector d β m δ n i
  have y : within m Φ := fun j _ => comp_unit (trace_ok d ad β m j) t _ _
  obtain ⟨z,b,w⟩ := h.2 Φ y
  have r := sum_over_prefix d.m ((deviations_ok d ad t β m v u n).unit i)
    (β:=β) (δ:=spectralConstant M β m * z)
    (fun a l => w a u (firstPrefix M β) v l p ⟨_,rfl⟩ g)
  change lossMean d β m v δ u n i ≤ _ at r
  rw [← mul_assoc] at r
  rcases b with ez|⟨a,j,f,_,s,T,x,ez⟩
  · left; rw [ez] at r; grind only
  let e : Arrow M β m := (j,T,f)
  refine .inr ⟨e,⟨s,x⟩,r.trans (mul_le_mul_of_nonneg_left ?_ (multiplier_pos M β m).le)⟩
  have o : M.mem (inputCell M a) (ActualBorel M) := native_borel_cylinder _ _
  rw [ez]
  exact means_order d.m (moved_ok d ad t n e) o (actualBorel_sigma M).2.1
    ((actualBorel_spec _).mp o).1 i

theorem vector_collapse (ad : AD M) (h : systemGap d β m) (p : conullAt d (edgesFinite d β m))
    (z : 0 < width M m) (g : star (width M m) v) (r : 0 < ε) :
    ∃ δ, 0 < δ ∧ narrow δ ∧ ∀ u, star (width M m) u → ∀ n,
      fold (pow n) (lossMean d β m v δ u n) ≤ ε := by
  let C := multiplier M β m
  have a : 0 < C := multiplier_pos M β m
  obtain ⟨c,b,w⟩ := finite_envelope (finite_arrows M β m z) M
  obtain ⟨k,q⟩ := density_small (mul_nonneg b a.le) r
  obtain ⟨δ,j,t,f⟩ := light_edges d ad p z (density_pos k)
  refine ⟨δ,j,t,fun u y n => ?_⟩
  rw [mul_assoc] at q
  refine le_trans (w (pow n) (C*density k) (fun e i => C*edgeRow d δ n e i) _
    ((deviations_ok d ad t β m v u n).meansC _ _) ?_
    (fun i _ => coordinate_bound d ad t h y g n i)) q.le
  intro e l
  have o : RC (edgeRow d δ n e) := (moved_ok d ad t n e).meansC _ _
  exact ⟨(RC.const _).mul o,fun i => mul_nonneg a.le (cutVal_nonnegative _),by
    rw [fold_scale o]; exact mul_le_mul_of_nonneg_left (f n e l) a.le⟩
end IU881.Freeze.Block.Fourier
