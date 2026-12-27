import IU881SingletonRecords
import IU863Count
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc mul_one one_mul
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
open IU821FO (Level InCyl Cyl cyl_eq own agreeCyl pow size slice Region Local OpenAt)
open IU863.Labels
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4400000
set_option maxRecDepth 5100
variable {G B μ E X Y Z F L R T : M.obj} {p x z : Real M} {a n w k h l b : N M} {U : Real M}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M)
theorem fold_same (m : N M) (z : SR M) :
    fold m (fun _ => z) = z * ordVal m := by
  have h : fold m (fun _ => (1 : SR M)) = ordVal m := congrArg FC.re (sum_ones m)
  have e := fold_scale (RC.const (1 : SR M)) m z
  simpa only [h,mul_one] using e

theorem slice_bound (p : NativeFair M μ) {P : Real M → Prop} (c : Region M P)
    (s : Local n P) (e : M.mem E (ActualBorel M)) (b : ∀ x : Real M, P x → M.mem x.v E) :
    density n * ordVal (size P n) ≤ amount M μ E := by
  obtain ⟨W,w⟩ := IU821FO.size_card c n
  let u := val M W
  let A := fun i => inputCell M (u i)
  have v : ObjBank A := fun _ _ _ i => inputCellV (Num.val (V.const _) i)
  have l (i) (h : i < size P n) : Level n (u i) := by
    obtain ⟨x,r,_⟩ := w.has h
    exact ⟨x,r⟩
  have x : ∀ i j, i < j → j < size P n → ∀ a, ¬(M.mem a (A i) ∧ M.mem a (A j)) := by
    rintro i j q h a ⟨f,g⟩
    have t := trans q h
    have z := ((canonical_word (l _ t) _).mp ((inputCell_spec _ _).mp f).2).trans
      ((canonical_word (l _ h) _).mp ((inputCell_spec _ _).mp g).2).symm
    exact ne_of_lt q (w.1 i j t h z)
  obtain ⟨a,g⟩ := bank_result (raw_add p) v (size P n) (fun _ _ => prefix_borel _) x
  have j : M.sub (rangeSet (size P n) A) E := by
    intro y t
    obtain ⟨q,i,h,f⟩ := (range_spec v _ _).mp t
    obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp q
    have z : u i = Cyl x n := by
      rw [inputCell_spec,view_eq,canonical_word (l i h)] at f
      exact f.2
    apply b
    exact IU821FO.from_slice s (z ▸ (show IU821FO.slice P n (u i) from w.has h))
  have t : RC (fun i => amount M μ (A i)) :=
    fun _ _ _ r => cutValV ((V.const μ).rd (v r))
  have f : fold (size P n) (fun i => amount M μ (A i)) = amount M μ (rangeSet (size P n) A) :=
    congrArg FC.re g
  rw [← fold_same,← fold_congr t (RC.const (density n)) (n:=size P n)
    (fun i h => prefix_density p (l i h)),f]
  exact amount_order p a e j

def sixth (M : Model.{u}) := S (S (S (S (S (S (0 : N M))))))

theorem sixth_density (M : Model.{u}) : 64 * density (sixth M) = 1 := by
  have s (i : N M) : 2 * density (S i) = density i := density_half i
  have q := density_inverse (0 : N M)
  rw [period,pow,IU821FO.stretch_zero,ord_one,one_mul] at q
  unfold sixth
  have h₀ := s 0
  have h₁ := s (S 0)
  have h₂ := s (S (S 0))
  have h₃ := s (S (S (S 0)))
  have h₄ := s (S (S (S (S 0))))
  have h₅ := s (S (S (S (S (S 0)))))
  grind only

theorem slice_small (p : NativeFair M μ) {P : Real M → Prop} (c : Region M P)
    (s : Local n P) (e : smallWindow M μ U (sixth M)) (v : ∀ x, P x → OpenAt U 0 x) :
    64 * ordVal (size P n) ≤ period n := by
  obtain ⟨E,g,l,k⟩ := e
  have q := (slice_bound p c s (actualBorel_open g) (fun x t => (k x).mpr (v x t))).trans (le_of_lt l)
  have a := mul_le_mul_of_nonneg_left q (show 0 ≤ (64 : SR M) by grind only)
  rw [sixth_density] at a
  have y := mul_le_mul_of_nonneg_left a (period_pos n).le
  rw [mul_one,mul_left_comm (period n),← mul_assoc (period n),density_inverse,one_mul] at y
  exact y
end IU881.Freeze.Block.Fourier
