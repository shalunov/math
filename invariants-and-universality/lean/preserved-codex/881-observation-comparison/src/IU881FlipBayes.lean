import IU881RefinedDigit
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

/-- Keep the leading factor even on histories with zero kernel mass. -/
theorem bayes_full_product (ad : AD M) (n j : N M) (h : Level k a) (t : b = 0 ∨ b = 1) (z : Real M) :
    CutMul M (prefixWeight d a z) (CutMul M (flipPosterior d n a j z) (refinedBit d n a j b z)) =
      CutMul M (prefixWeight d (extend a b) z) (flipPosterior d n (extend a b) j z) := by
  rw [← cut_mul_assoc ((prefix_unit d ad a).r.cut z) ((posterior_unit d ad n a j).r.cut z)
      ((refined_unit d ad n j h t).r.cut z),posterior_product d ad,refined_product d ad n j h t,
      posterior_product d ad]

theorem bayes_step (ad : AD M) (n j : N M) (h : Level k a) (t : b = 0 ∨ b = 1)
    {z : Real M} (v : M.mem z.v (kernelNames d)) (u : prefixWeight d a z ≠ M.empty) :
    CutMul M (flipPosterior d n a j z) (refinedBit d n a j b z) =
      CutMul M (nextCut d a b z) (flipPosterior d n (extend a b) j z) := by
  have c := prefix_unit d ad a
  have q : UnitRail M (nextCut d a b) := ⟨next_rails d a b,next_bound d a b⟩
  have r := posterior_unit d ad n (extend a b) j
  have w := q.mul r
  apply positive_cancel (c.r.cut z) (c.b z) u
    (((posterior_unit d ad n a j).mul (refined_unit d ad n j h t)).r.cut z) (w.r.cut z) (w.b z)
  rw [bayes_full_product d ad n j h t,← cut_mul_assoc (c.r.cut z) (q.r.cut z) (r.r.cut z),
    prefix_on_names d ad v h,prefix_on_names d ad v (child h t),
    next_product d ((names_mem d z).mp v).1 h t]

theorem posterior_tower (ad : AD M) (n j : N M) (h : Level k a)
    {z : Real M} (v : M.mem z.v (kernelNames d)) (u : prefixWeight d a z ≠ M.empty) :
    CutAdd M (CutMul M (nextCut d a 0 z) (flipPosterior d n (extend a 0) j z))
      (CutMul M (nextCut d a 1 z) (flipPosterior d n (extend a 1) j z)) = flipPosterior d n a j z := by
  have r := (posterior_unit d ad n a j).r.cut z
  have l := (refined_unit d ad n j h (Or.inl (rfl : (0 : N M) = 0))).r.cut z
  have w := (refined_unit d ad n j h (Or.inr (rfl : (1 : N M) = 1))).r.cut z
  rw [← bayes_step d ad n j h (.inl rfl) v u,← bayes_step d ad n j h (.inr rfl) v u,
    ← cut_left_distrib r l w,refined_one d ad n j h,cut_mul_one r]

theorem bayes_ratio (ad : AD M) (n j : N M) (h : Level k a) (t : b = 0 ∨ b = 1)
    {z : Real M} (v : M.mem z.v (kernelNames d)) (u : prefixWeight d a z ≠ M.empty)
    (r : flipPosterior d n a j z ≠ M.empty) :
    refinedBit d n a j b z = ratio M (flipPosterior d n a j z)
      (CutMul M (nextCut d a b z) (flipPosterior d n (extend a b) j z)) := by
  have p := posterior_unit d ad n a j
  have q := refined_unit d ad n j h t
  rw [← bayes_step d ad n j h t v u]
  exact ratio_unique ⟨p.r.cut z,(p.mul q).r.cut z,subNil _,weakMul (p.r.cut z) (q.r.cut z) (q.b z),
    p.b z⟩ r (q.r.cut z) (q.b z) rfl

theorem flip_tower_test (ad : AD M) (n j : N M) (h : Level k a) (e : M.mem E (ActualBorel M)) :
    railIntegral (onTape d (flipPosterior d n a j)) d.μ (historyEvent d a E) =
      CutAdd M
        (railIntegral (onTape d (flipPosterior d n (extend a 0) j)) d.μ (historyEvent d (extend a 0) E))
        (railIntegral (onTape d (flipPosterior d n (extend a 1) j)) d.μ (historyEvent d (extend a 1) E)) := by
  have v := borel_meet (index_borel d n j) (pull_borel d.e e)
  rw [flip_unweighted d ad n _ j e,flip_unweighted d ad n _ j e,flip_unweighted d ad n _ j e]
  unfold markedTest marked
  rw [meet_assoc,meet_assoc,meet_assoc]
  exact fork_mass d.m.1 (mark_fork h _) (marked_borel _ v) (marked_borel _ v)

end IU881.Freeze
