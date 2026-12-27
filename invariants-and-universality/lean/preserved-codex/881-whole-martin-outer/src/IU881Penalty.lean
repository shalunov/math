import IU881SiblingSum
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
variable {R₁ : N M → N M → Real M → M.obj}

theorem weight_star {A₁ : N M → M.obj} (u : M.mem X (NumberCuts M))
    (t : ∀ v, star (width M m) v → M.mem (A₁ v) (NumberCuts M)) :
    starSum m (fun v => CutMul M X (A₁ v)) = CutMul M X (starSum m A₁) := by
  refine Eq.trans ?_ (tree_scale (star_typed t) u)
  apply tree_congr
  intro v _
  by_cases e : star (width M m) v <;> simp [e,cut_mul_zero u]

theorem child_reader (h : Level (start l m n) a) (u : belowWord m a c) :
    Cyl (unword c) (start l m n) = a ∧ Cyl (unword c) (start l m (S n)) = c := by
  have f := (canonical_word (at_next h u) _).mp (unword_cyl c)
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl,g⟩ := child_prefix x u
  refine ⟨?_,f.symm⟩
  have r : start l m n ≤ start l m (S n) := by rw [start_step]; exact leP _ _
  exact (lower_cell r f).symm.trans (cyl_eq g).symm

variable {S₁ : N M → M.obj}

def penalty (m : Nat) (a : N M) (y : Real M) (t : M.obj) :=
  treeSum m a (fun b => CutMul M (rest m a b (fun c => raw d m a c y))
    (squareChange M (raw d m a b y) t))

def penaltyPath (l : N M) (m : Nat) (T : N M → M.obj) (x : Real M) (n : N M) :=
  penalty d m (Cyl x (start l m n)) (observes d x) (T n)

theorem complement_weight (ad : AD M) (e : Level k a) (u : belowWord m a c) (y : Real M) :
    CutAdd M (raw d m a c y) (rest m a c (fun b => raw d m a b y)) = CutOne M :=
  (rest_sum e (raw_typed d ad e m y) u).trans (raw_one d ad e m y)

theorem penalty_identity (ad : AD M) (t : realSequence M S₁) (l : N M) (m : Nat)
    (n : N M) (x : Real M) :
    starSum m (fun v => drift d l m S₁ v n x) = penaltyPath d l m S₁ x n := by
  let y := observes d x
  let a := Cyl x (start l m n)
  let R := fun v c => childResidual d l m S₁ v n c y
  let Q := fun c => raw d m a c y
  let W := fun c => squareChange M (Q c) (S₁ n)
  have e : Level (start l m n) a := ⟨x,rfl⟩
  have h := raw_typed d ad e m y
  have w : typedOn m a W := by
    have b : UnitRail M (fun _ => S₁ n) := ⟨fixedRails (t.unit n).1,fun _ => (t.unit n).2⟩
    exact fun _ u => ((raw_unit d ad e u).change b).r.cut y
  have p (v : N M) : typedOn m a (R v) := fun _ g =>
    ((child_residual d ad l m t v).child e g).r.cut y
  have j : ∀ v, star (width M m) v → typedOn m a (fun c => CutMul M (Q c) (R v c)) :=
    fun v _ c u => cutMul_mem (h c u) (p v c u)
  refine (swap_star (A₂:=fun v c => CutMul M (Q c) (R v c)) j).trans
    (Eq.trans ?_ (swap_rest h w))
  apply tree_congr
  intro c u
  refine (weight_star (A₁:=fun v => R v c) (h c u) (fun v _ => p v c u)).trans ?_
  obtain ⟨s,f⟩ := child_reader e u
  have b : typedOn m (Cyl (unword c) (start l m n)) W := s.symm ▸ w
  have o := sibling_sum (unword c) b
  rw [s,f] at o
  refine congrArg (fun H => CutMul M (Q c) H) (Eq.trans ?_ o)
  apply star_congr
  intro v _
  unfold R childResidual
  rw [s]

theorem penalty_series (ad : AD M) (t : realSequence M S₁) (p : conullAt d (straightAt d β m S₁))
    (w : 0 < width M m) :
    conullAt d (fun x => CutSummable M (penaltyPath d (width M β) m S₁ x)) := by
  obtain ⟨U,e,h⟩ := conull_tags d (P:=fun v x =>
    CutSummable M (fun n => drift d (width M β) m S₁ v n x))
    _ (tags_finite M m) (fun _ g => drift_summable d ad t p w g)
  refine ⟨U,e,fun x u => ?_⟩
  have f := star_series (m:=m) (J:=fun v n => drift d (width M β) m S₁ v n x) (h x u)
  simp only [penalty_identity d ad t] at f
  exact f
end IU881.Freeze.Block.Fourier
