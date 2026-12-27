import IU881Straightening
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

theorem conull_finite_means (h : Process M Z₁) (c : 0 ≤ δ)
    (g : ∀ n : N M, fold n (means M d.μ (IU882.C M) Z₁) ≤ δ) :
    conullAt d (fun x => CutSummable M (fun n => Z₁ n x)) := by
  have t := summability_test h
  refine ⟨_,(amount_full d.m t.borel).mpr ?_,fun _ e => (tapeSet_real t.code _).mp e⟩
  apply le_antisymm (amount_unit d.m t.borel).2
  apply scale_vanish c
  intro n
  have a := period_pos n
  have p := fun k => h.cut_test k a.le
  obtain ⟨E,e,b,r⟩ := cover_lengths (P:=fun i x => fold i (sequenceAt Z₁ x) ≤ period n)
    d.m (fun i v => (h.valueV i v).le (SV.const _)) p
    (ε:=δ * density n) (fun k => by
      have y := (p k).borel
      let F := tapeSet M (fun x => fold k (sequenceAt Z₁ x) ≤ period n)
      refine ⟨F,y,?_,fun x z i l => (h.partial x (.inr l)).trans ((tapeSet_real (p k).code _).mp z)⟩
      have w := finite_markov d.m h a.le k ((actualBorel_sigma M).2.2.1 _ y)
        (fun x v => le_of_not_ge (fun u => (complement_real _ _).mp v ((tapeSet_real (p k).code _).mpr u)))
      have o := mul_le_mul_of_nonneg_right (w.trans (g k)) (step_nonnegative n)
      rw [mul_comm (period n),mul_assoc,density_inverse,_root_.mul_one] at o
      exact (complement_mass d.m y).symm.le.trans (by rw [add_comm]; exact add_le_add_right o _))
  have z := amount_order d.m e t.borel (by
    intro i j
    obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp e).1 _ j)
    exact (tapeSet_real t.code _).mpr ((h.summable x).mpr ⟨_,r x j⟩))
  grind only

def keep (Z : N M → Real M → M.obj) (a n : N M) (x : Real M) :=
  fold n (sequenceAt Z x) ≤ ordVal a

def stopped (Z W : N M → Real M → M.obj) (a n : N M) (x : Real M) :=
  if keep Z a n x then W n x else M.empty

theorem stop_process (p : Process M Z₁) (q : Process M Z₂) (a : N M) :
    Process M (stopped Z₁ Z₂ a) := by
  refine ⟨fun n v => V.ite ((p.valueV n v).le (SV.const _)) (q.code n v) (V.const _),fun n => ?_⟩
  refine ⟨CutRails.branch (p.cut_test n (ord_nonneg a)) (q.unit n).r (fixedRails (numerical_zero _)),
    fun z => ?_⟩
  unfold stopped; split
  · exact (q.unit n).b _
  exact subNil _

theorem stop_early (p : Process M Z₁) (q : Process M Z₂) (a : N M) (x : Real M)
    (t : keep Z₁ a n x) :
    fold n (sequenceAt (stopped Z₁ Z₂ a) x) = fold n (sequenceAt Z₂ x) := by
  apply fold_congr ((stop_process p q a).seq x).1 (q.seq x).1
  intro i l
  have e : keep Z₁ a i x := (p.partial x (.inr l)).trans t
  rw [sequenceAt,stopped,ite_eq_left e]; rfl

theorem stop_bound (p : Process M Z₁) (a n : N M) (x : Real M) :
    fold n (sequenceAt (stopped Z₁ Z₁ a) x) ≤ ordVal a + 1 := by
  have f := (stop_process p p a).seq x
  apply D.ind (r:=fun j => fold j (sequenceAt (stopped Z₁ Z₁ a) x) ≤ ordVal a + 1)
    ((f.1.folded (Num.norm (V.root M))).le (SV.const _)) _ _ n
  · rw [fold_zero f.1]; have := ord_nonneg a; grind only
  intro i ih
  rw [fold_succ f.1]
  by_cases w : keep Z₁ a i x
  · have v := stop_early p p a x w
    have t := (f.2 i).2
    unfold keep at w; grind only
  rw [show sequenceAt (stopped Z₁ Z₁ a) x i = 0 by rw [sequenceAt,stopped,ite_eq_right w,cv_zero],add_zero]
  exact ih

def transfers (M : Model.{u}) (μ : M.obj) (Z W : N M → Real M → M.obj) :=
  ∀ a n, integ M μ (stopped Z Z a n) (IU882.C M) = integ M μ (stopped Z W a n) (IU882.C M)

theorem stopped_finite (p : Process M Z₁) (q : Process M Z₂) (w : transfers M d.μ Z₁ Z₂) (a : N M) :
    conullAt d (fun x => CutSummable M (fun n => stopped Z₁ Z₂ a n x)) := by
  have h := stop_process p p a
  have t : 0 ≤ ordVal a + 1 := add_nonneg (ord_nonneg _) zero_le_one
  apply conull_finite_means d (stop_process p q a) t
  intro n
  have f := (fold_between (n:=n) d.m h (actualBorel_sigma M).2.1 (le_refl 0) t
    (fun x _ => ⟨fold_nonnegative (h.seq x).1 (fun i _ => ((h.seq x).2 i).1),stop_bound p a n x⟩)).2
  have u : means M d.μ (IU882.C M) (stopped Z₁ Z₁ a) =
      means M d.μ (IU882.C M) (stopped Z₁ Z₂ a) := funext (w a)
  rwa [amount_top d.m,_root_.mul_one,u] at f
end IU881.Freeze.Block.Fourier
