import IU881Prediction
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

theorem fold_inc (h : RC J) (g : ∀ i, 0 ≤ J i) (u : a ≤ b) : fold a J ≤ fold b J := by
  rcases split_sum a (S b) b (tll (next b) (leQ a _)) with e | ⟨j,_,e⟩
  · exact (nlt u e).elim
  rw [e,fold_append h]
  exact le_add_of_nonneg_right (fold_nonnegative (J:=fun i => J (a +ₘ i))
    (fun _ _ _ v => h ((Num.const _).add v)) (fun _ _ => g _))

theorem series.late (h : series J) (g : ∀ i, 0 ≤ J i) (u : 0 < δ) :
    ∃ n, ∀ i, n ≤ i → J i < δ := by
  obtain ⟨p,c,q⟩ := h
  by_contra b
  have r (n : N M) : ∃ i, n ≤ i ∧ δ ≤ J i := by
    by_contra w
    exact b ⟨n,fun i t => lt_of_not_ge (fun y => w ⟨i,t,y⟩)⟩
  have v (n : N M) : ∃ i, ordVal n * δ ≤ fold i J := by
    apply D.ind (r:=fun j => ∃ i, ordVal j * δ ≤ fold i J) _ _ _ n
    · apply D.exN
      exact ((ordV (Num.norm (V.root M)).up).mul (SV.const _)).le (p.folded (Num.norm (V.last _)))
    · exact ⟨0,by rw [ord_zero,fold_zero p]; grind only⟩
    rintro i ⟨k,t⟩
    obtain ⟨j,y,z⟩ := r k
    refine ⟨S j,?_⟩
    have e := t.trans (fold_inc p g y)
    rw [ord_succ,fold_succ p]; grind only
  have e := q 0
  rw [fold_zero p] at e
  obtain ⟨n,t⟩ := density_small e u
  obtain ⟨i,z⟩ := v (pow n)
  have a := mul_le_mul_of_nonneg_right (z.trans (q i)) (step_nonnegative n)
  rw [mul_comm (ordVal _),mul_assoc,show ordVal (pow n) * density n = 1 from density_inverse _,_root_.mul_one] at a
  exact t.not_ge a

variable {S₁ : N M → M.obj}

def predicts (l : N M) (m : Nat) (T : N M → M.obj) (x : Real M) :=
  ∃ n, ∀ i, n ≤ i → isRevealed m T i → Cyl x (start l m (S i)) = champion d l m x i

theorem paid_mistake (l : N M) (m : Nat) (T : N M → M.obj) (x : Real M) (i : N M) :
    paid d l m (mistake d l m T) i x =
      if isRevealed m T i ∧ Cyl x (start l m (S i)) ≠ champion d l m x i then CutOne M else M.empty := by
  have e := (child_reader (l:=l) (m:=m) (n:=i) ⟨x,rfl⟩ (actual_child l m i x)).1
  unfold paid alongHistory mistake
  rw [e]
  rfl

theorem eventually_predicts (ad : AD M) (t : realSequence M S₁) (g : 0 < width M m)
    (h : conullAt d (fun x => series (revealError d l m S₁ x))) :
    conullAt d (predicts d l m S₁) := by
  have w := mistake_ok d ad l m t
  have f := forecast_process d ad w
  have s : sumsOn d (forecast d l m (mistake d l m S₁)) := by
    obtain ⟨E,e,j⟩ := h
    refine ⟨E,e,fun x u => (f.summable x).mpr ?_⟩
    have b : sequenceAt (forecast d l m (mistake d l m S₁)) x = revealError d l m S₁ x :=
      funext (mistake_forecast d ad l m S₁ x)
    rw [b]; exact (j x u).2
  obtain ⟨E,e,j⟩ := (predictable_iff d ad w g).mpr s
  have p := paid_process d w
  refine ⟨E,e,fun x u => ?_⟩
  have y : series (sequenceAt (paid d l m (mistake d l m S₁)) x) :=
    ⟨(p.seq x).1,(p.summable x).mp (j x u)⟩
  obtain ⟨n,r⟩ := y.late (fun i => ((p.seq x).2 i).1) zero_lt_one
  refine ⟨n,fun i v o => ?_⟩
  by_contra z
  have a := r i v
  rw [sequenceAt,paid_mistake,ite_eq_left (And.intro o z),cv_one] at a
  exact lt_irrefl _ a
end IU881.Freeze.Block.Fourier
