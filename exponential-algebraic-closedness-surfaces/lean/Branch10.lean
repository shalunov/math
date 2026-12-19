module
public import Derive10
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Path
open Local
variable {n : ℕ} {a : ℝ} {r : ℝ → Space n} {p : ℝ → Point n}

theorem from_graph (h : intervalGraph true (pairVars n) (fun t => (r t,p t)))
    {v : Space n × Point n → ℂ} (hv : v ∈ pairVars n) :
    Read (fun t => if t ∈ Icc (0:ℝ) 1 then v (r t,p t) else 0) := by
  intro α U t z ht hz
  have hin : Pred U (fun b => t b ∈ Icc (0:ℝ) 1) := by
    simpa only [not_lt,mem_Icc] using ((lt ht (lit 0)).neg.conj (lt (lit 1) ht).neg)
  have hs : Pred U (fun b => ∃ x : Space n, ∃ y : Point n, (t b ∈ Icc (0:ℝ) 1 ∧
      (r (t b),p (t b)) = (x,y)) ∧ v (x,y) = z b) := by
    apply exV (fun b x => ∃ y : Point n, (t b ∈ Icc (0:ℝ) 1 ∧
      (r (t b),p (t b)) = (x,y)) ∧ v (x,y) = z b)
    let W := extra (extra U n) n
    let k : (α × Point n) × Point n → ℝ × Space n × Point n :=
      fun b => (t b.1.1,readV b.1.2,b.2)
    have he (w) (hw : w ∈ pairVars n) : Expr true W (fun b => w (k b).2) := by
      rcases hw with ⟨_,⟨j,rfl⟩,rfl⟩|⟨_,⟨j,rfl⟩,rfl⟩
      · exact wc (read_tuple U n j) n
      exact .var (.inr ⟨j,rfl⟩)
    have hg := Form.subst_input (b' := true) (V := W) h id k (by
      rintro _ (rfl|⟨w,hw,rfl⟩)
      · exact wc (wc ht n) n
      exact he w hw)
    exact Form.ex (hg.conj (Form.eq (he v hv) (shift (shift hz n) n)))
  apply (either hs (hin.neg.conj (Form.eq (.const 0) hz))).congr
  intro b
  by_cases h : t b ∈ Icc (0:ℝ) 1
  · simp only [h,true_and,not_true_eq_false,false_and,or_false,ite_true]; constructor
    · rintro ⟨_,_,e,hv⟩; rw [e]; exact hv
    exact fun he => ⟨_,_,rfl,he⟩
  simp [h]

theorem coord_rep (ha : a ∈ Ioo (0:ℝ) 1)
    (h : intervalGraph true (pairVars n) (fun t => (r t,p t)))
    {v : Space n × Point n → ℂ} (hv : v ∈ pairVars n) :
    ∃ x : H a, Rep x (fun t => v (r t,p t)) := by
  let f := fun t => if t ∈ Icc (0:ℝ) 1 then v (r t,p t) else 0
  refine ⟨⟨raw a f,f,from_graph h hv,rfl⟩,raw_eq.mpr ?_⟩
  filter_upwards [Ioo_mem_nhdsGT ha.2] with t ht
  exact ite_eq_left (show t ∈ Icc (0:ℝ) 1 from ⟨(ha.1.trans ht.1).le,ht.2.le⟩)

def branch (b : ℂ) (z : ℂ) := Complex.log b + Complex.log (z / b)

/-- Normalize at b, including when b is on the negative real ray. -/
theorem branch_at {b : ℂ} (hb : b ≠ 0) :
    AnalyticAt ℂ (branch b) b ∧ HasDerivAt (branch b) b⁻¹ b := by
  have hs : b / b ∈ Complex.slitPlane := by simp [div_self hb]
  constructor
  · exact analyticAt_const.add ((show AnalyticAt ℂ (fun z : ℂ => z / b) b from analyticAt_id.div_const).clog hs)
  have h := (((hasDerivAt_id' b).div_const b).clog hs).const_add (Complex.log b)
  simp only [div_self hb,div_one,one_div] at h; exact h

theorem branch_near {f g : ℝ → ℂ} (hc : ContinuousAt f a)
    (he : ∀ᶠ t in 𝓝 a, Complex.exp (f t) = g t)
    (h0 : f a = Complex.log (g a)) :
    ∀ᶠ t in 𝓝 a, f t = branch (g a) (g t) := by
  have ht : Tendsto (fun t => (f t - f a).im) (𝓝 a) (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_im.continuousAt.comp (hc.sub (continuousAt_const (y := f a)))).tendsto
  filter_upwards [ht (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos),he] with t h e
  unfold branch
  rw [← h0,← e,← he.self_of_nhds,← Complex.exp_sub,Complex.log_exp h.1 h.2.le]
  abel

variable {K : Type} [Field K] [Algebra ℂ K] {q : (Point n → ℂ) →ₐ[ℂ] K}
  {F : fiberRing q} {E : Set (Point n)} {D : Display (q := q) F} {P : Pattern (ExpIndex n)}

structure Lift (D : Display (q := q) F) (P : Pattern (ExpIndex n)) (E : Set (Point n))
    (a : ℝ) where
  r : ℝ → Space n
  p : ℝ → Point n
  ha : a ∈ Ioo (0:ℝ) 1
  alg : intervalGraph false (vars n) r
  an : AnalyticOnNhd ℝ r (Ioo (0:ℝ) 1)
  cont : ContinuousOn p (Icc (0:ℝ) 1)
  X : Fin n → H a
  Y : Fin n → H a
  M : Fin n → H a
  rx : ∀ j, Rep (X j) (fun t => (p t).1 j)
  ry : ∀ j, Rep (Y j) (fun t => (p t).2 j)
  rm : ∀ j, Rep (M j) (fun t => (r t j:ℂ))
  star : ∀ t ∈ Icc (0:ℝ) 1, D.star E P (p t)
  logeq : ∀ t ∈ Icc (0:ℝ) 1, ∀ j,
    (p t).1 j = Complex.log ((p t).2 j) + (r t j:ℂ)*turn
  i : ↥F.support
  j : ↥F.support
  same : pair P i.val j.val
  moves : ∀ c : ℂ, ¬ (∀ᶠ t in 𝓝[>] a, mon (p t).2 i.val / mon (p t).2 j.val = c)

theorem lift_at (h : WitnessArc D P E) : ∃ a, Nonempty (Lift D P E a) := by
  obtain ⟨r,u,p,hp,hc,hg,ht,i,j,hij,a,ha,hm⟩ := h
  choose X rx using fun l : Fin n => coord_rep ha hg
    (v := fun z => z.2.1 l) (.inr ⟨_,⟨.inl l,rfl⟩,rfl⟩)
  choose Y ry using fun l : Fin n => coord_rep ha hg
    (v := fun z => z.2.2 l) (.inr ⟨_,⟨.inr l,rfl⟩,rfl⟩)
  choose M rm using fun l : Fin n => coord_rep ha hg
    (v := fun z => (z.1 l : ℂ)) (.inl ⟨_,⟨l,rfl⟩,rfl⟩)
  exact ⟨a,⟨r,p,ha,hp.2.2.2.1,hp.2.2.2.2.1,hc,X,Y,M,rx,ry,rm,fun t h => (ht t h).1,
    fun t h => (ht t h).2.1,i,j,hij,hm⟩⟩
end EAC.ResultI.Count.HP.Path
end
