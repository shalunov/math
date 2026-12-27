import IU881BayesDistance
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

variable {s t : N M → M.obj}

theorem partial_monotone (w : wordTable M (NumberCuts M) s) {i j : N M} (e : i ≤ j) :
    M.sub (SumTo M (wordGraph M s) i) (SumTo M (wordGraph M s) j) := by
  let G := wordGraph M s
  revert e
  apply D.ind (r:=fun j => i ≤ j → M.sub (SumTo M G i) (SumTo M G j)) _ _ _ j
  · have y := Num.norm (V.root M)
    exact ((Num.const i).le y).imp (dsub (V.const _) (vSumTo (V.const G) y))
  · rintro (rfl|v)
    · exact subId _
    exact (lt0 _ v).elim
  intro n ih e
  rcases e with rfl|v
  · exact subId _
  have a := accSum w.1 w.2
  exact subChain (ih (ltS.mp v)) (by
    rw [show SumTo M G (S n) = CutAdd M (SumTo M G n) (s n) from a.step n]
    exact cut_add_increasing (a.value n) (a.term n))

theorem finite_rational_bound (w : wordTable M (NumberCuts M) s)
    (c : QPos M) (h : ∀ i, M.sub (s i) (RationalCut M c)) (k : N M) :
    M.sub (SumTo M (wordGraph M s) k) (RationalCut M (scaleBy c k)) := by
  have p := accSum w.1 w.2
  apply D.ind (r:=fun i => M.sub (SumTo M (wordGraph M s) i) (RationalCut M (scaleBy c i))) _ _ _ k
  · exact dsub p.code (vScaledCut c (Num.norm (V.root M)))
  · rw [p.start]; exact subNil _
  intro i ih
  rw [p.step,rationalCut_congr (scale_succ c i),← cut_add_rational]
  exact cut_add_mono (p.value i) (p.term i) (rationalCut_mem _) (rationalCut_mem _) ih (h i)

/-- A model-finite omitted prefix is bounded inside the same cut field. -/
theorem eventual_sum_comparison (w : wordTable M (NumberCuts M) s)
    (c : QPos M) (h : ∀ i, M.sub (s i) (RationalCut M c)) (v : CutSummable M t)
    (k : N M) (δ : QPos M)
    (e : ∀ i, k ≤ i → M.sub (CutMul M (RationalCut M δ) (s i)) (t i)) :
    CutSummable M s := by
  obtain ⟨z,q,l⟩ := v
  have a := accSum w.1 w.2
  have b := accSum z.1 z.2
  let r := qDiv (qOne M) δ
  have rr := rationalCut_mem r
  have f := rationalCut_mem δ
  have g (i) (u : k ≤ i) : M.sub (s i) (CutMul M (RationalCut M r) (t i)) := by
    have y := cut_left_scale_mono rr (cutMul_mem f (a.term i)) (b.term i) (e i u)
    rw [← cut_mul_assoc rr f (a.term i),cut_mul_rational,rationalCut_congr (q_mul_div_cancel _ _)] at y
    exact subChain (show M.sub (s i) (CutMul M (CutOne M) (s i)) from by
      rw [unitMul (a.term i)]; exact subId _) y
  have t' := accScale b rr
  have u := rationalCut_mem (scaleBy c k)
  have pre (i) (s' : i ≤ k) : M.sub (SumTo M (wordGraph M s) i)
      (CutAdd M (RationalCut M (scaleBy c k)) (CutMul M (RationalCut M r) (SumTo M (wordGraph M t) i))) :=
    subChain (partial_monotone w s') (subChain (finite_rational_bound w c h k)
      (cut_add_increasing u (t'.value i)))
  have bound (i) : M.sub (SumTo M (wordGraph M s) i)
      (CutAdd M (RationalCut M (scaleBy c k)) (CutMul M (RationalCut M r) (SumTo M (wordGraph M t) i))) := by
    apply D.ind (r:=fun i => M.sub (SumTo M (wordGraph M s) i)
      (CutAdd M (RationalCut M (scaleBy c k)) (CutMul M (RationalCut M r) (SumTo M (wordGraph M t) i))))
      (dsub a.code (vCutOp false (V.const _) t'.code)) (pre 0 (zle k)) _ i
    intro m ih
    rcases total k m with y|y
    · rw [a.step,t'.step,← cut_add_assoc u (t'.value m) (t'.term m)]
      exact cut_add_mono (a.value m) (a.term m) (cutAdd_mem u (t'.value m)) (t'.term m) ih (g m y)
    exact pre _ (Sle.mpr y)
  refine ⟨w,qAdd (scaleBy c k) (qMul r q),?_⟩
  rw [← cut_add_rational,← cut_mul_rational]
  intro x p
  obtain ⟨i,y⟩ := (countableCutSum_has _ _).mp p
  exact cut_add_mono u (t'.value i) u (cutMul_mem rr (rationalCut_mem q)) (subId _)
    (cut_left_scale_mono rr (b.value i) (rationalCut_mem q)
      (fun _ h' => l _ ((countableCutSum_has _ _).mpr ⟨i,h'⟩))) _ (bound i _ y)

end IU881.Freeze
