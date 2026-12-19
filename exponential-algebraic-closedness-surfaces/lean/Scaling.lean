module
public import Arc
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI
variable {n k : ℕ} {V : Set (Point n)} {R : Point n → Prop}

/-- In the notation of lines 1276–1298, dim(x,y^F) ≥ dim F + 1 for
each nonzero proper row space. This does not use a geometric fiber. -/
def SelectorRanks (V : Set (Point n)) :=
  ∀ k, 0 < k → k < n → ∀ A : Rows k n, Indep A → AtLeast V (joint A) (k+1)

theorem selector_ranks (s : Surface V) (st : Strict V) : SelectorRanks V := by
  intro k hk hkn A hA
  apply with_generic s.1.2.1
  intro K _ _ _ q hq
  have hl := rank_low (F := block A) s.1.1 hq (fun i => clear_pair A (Poly.x i))
    (st.2 _ hk hkn A hA)
  let M := geom K
  have hs : ran q (block A) ⊆ M.closure (ran q (joint A)) := by
    have hy := M.subset_closure (ran q (joint A)) (by simp [M,geom])
    have hx : ran q Prod.fst ⊆ ran q (joint A) := by rw [ran_joint]; exact subset_union_left
    rintro _ ⟨(j|j),rfl⟩
    · exact M.closure_mono hx (additive_span q A ⟨j,rfl⟩)
    · exact hy ⟨.inr j,rfl⟩
  exact rank_high hq (hl.trans ((M.cRk_mono hs).trans (M.cRk_closure _).le))

/-- Ordinary test, lines 1330–1337. The alternative records a proper
defect-one system annihilating the ordinary initial component. -/
def Annihilates (X : Set (Vec n)) (A : Rows k n) := ∀ x ∈ X, addMap A x = 0
def OrdinaryTest (V : Set (Point n)) (X : Set (Vec n)) :=
  ∀ k, 0 < k → k < n → ∀ A : Rows k n, Indep A →
    (AtLeast X (addMap A) 1 ∧ AtLeast V (joint A) (k+1)) ∨ AtLeast V (joint A) (k+2)
def DefectOne (V : Set (Point n)) (X : Set (Vec n)) :=
  ∃ k, 0 < k ∧ k < n ∧ ∃ A : Rows k n, Indep A ∧ Annihilates X A ∧
    AtLeast V (joint A) (k+1) ∧ ¬AtLeast V (joint A) (k+2)

theorem scaling_test (hr : SelectorRanks V) (X : Set (Vec n))
    (cone : ∀ x ∈ X, ∀ t : ℂ, t ≠ 0 → t • x ∈ X) :
    OrdinaryTest V X ∨ DefectOne V X := by
  classical
  by_cases hd : DefectOne V X
  · exact Or.inr hd
  left
  intro k hk hkn A ha
  have hj := hr k hk hkn A ha
  by_cases hz : Annihilates X A
  · exact Or.inr (by by_contra h; exact hd ⟨k,hk,hkn,A,ha,hz,hj,h⟩)
  unfold Annihilates at hz
  push Not at hz
  obtain ⟨x,hx,hn⟩ := hz
  obtain ⟨i,hi⟩ : ∃ i, addMap A x i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  left
  refine ⟨⟨⟨fun _ => i,fun _ _ _ => Subsingleton.elim ..⟩,?_⟩,hj⟩
  intro f hf h v
  have hzero : ∀ t : ℂ, t ≠ 0 → f (fun _ => t * addMap A x i) = 0 := by
    intro t ht
    have he : addMap A (t • x) i = t * addMap A x i := by
      simp only [addMap,lin,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    rw [← he]
    exact h _ (cone x hx t ht)
  have hc : Continuous f := by
    obtain ⟨P,hP⟩ := as_polynomial hf
    exact (funext hP).symm ▸ eval_cont P
  have hh : ∀ t : ℂ, f (fun _ => t * addMap A x i) = 0 := by
    intro t
    by_cases ht : t = 0
    · subst t
      have hct : Continuous (fun t : ℂ => f (fun _ => t * addMap A x i)) :=
        hc.comp (continuous_pi fun _ => continuous_id.mul continuous_const)
      exact tendsto_nhds_unique (hct.continuousWithinAt (s := {0}ᶜ) (x := 0))
        (tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact (hzero _ ht).symm))
    · exact hzero _ ht
  have he : v = fun _ => v 0 / addMap A x i * addMap A x i := by
    funext j
    rw [Subsingleton.elim j 0,div_mul_cancel₀ _ hi]
  exact (congrArg f he).trans (hh _)

/-- Data sufficient to pass from uniform convergence on a rescaled
coordinate box to a boundary-separated residual. The index can be a
subsequence of scales. Coordinates record the transverse graph
difference to leading order. A zero is never a field of this structure. -/
structure Window (V : Set (Point n)) (R : Point n → Prop) where
  K : ℕ → Set (Point n)
  v : ℕ → Point n
  D : ℕ → Point n → Vec n
  Z : ℕ → Point n → Vec n
  radius : ℝ
  pos : 0 < radius
  compact : ∀ j, IsCompact (K j)
  sub : ∀ j, K j ⊆ V
  test : ∀ j, v j ∈ K j
  good : ∀ j, ∀ p ∈ K j, R p
  graph_eq : ∀ j, ∀ p ∈ K j, D j p = 0 ↔ p = graph p.1
  continuous : ∀ j, ContinuousOn (D j) (K j)
  hol : ∀ j, ∀ p ∈ K j, ∀ᶠ y in 𝓝 p, DifferentiableAt ℂ (D j) y
  edge : ∀ j, ∀ p ∈ K j, K j ∉ 𝓝[V] p → radius ≤ ‖Z j p‖
  centre : Tendsto (fun j => Z j (v j)) atTop (𝓝 0)
  approx : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ p ∈ K j, ‖D j p - Z j p‖ < ε

theorem window_region (w : Window V R) : TestRegion V R := by
  have hr := w.pos
  have hq : 0 < w.radius / 4 := by linarith
  have ht := (w.centre.norm.eventually_lt_const (by simpa using hq : ‖(0 : Vec n)‖ < w.radius/4))
  obtain ⟨j,hj,he⟩ := (ht.and (w.approx _ hq)).exists
  refine ⟨w.K j,w.D j,w.v j,⟨w.compact j,w.sub j,w.test j,w.continuous j,?_,
    fun p hp _ => w.hol j p hp⟩,w.good j,w.graph_eq j⟩
  intro p hp hl
  by_contra hn
  have h1 := w.edge j p hp hn
  have h2 := he p hp
  have h3 := he _ (w.test j)
  have h4 := norm_le_norm_sub_add (w.D j (w.v j)) (w.Z j (w.v j))
  have h5 := norm_le_norm_sub_add (w.Z j p) (w.D j p)
  rw [norm_sub_rev] at h5
  change ‖w.Z j (w.v j)‖ < w.radius / 4 at hj
  linarith

theorem count_serves {x : ℝ → Vec 2 → Vec n} {O : Set (Vec 2)} {a b : ℕ}
    (h : CountPatch V R x O a b) : Served V R := by
  obtain ⟨c,t₀,_,ht,h⟩ := h
  obtain ⟨N,w,hw,lo,hi⟩ := h (t₀/2) (by linarith) (by linarith)
  by_contra hbad
  have hu := hi Finset.univ (fun i _ hR => hbad ⟨_,(hw i).2,hR⟩)
  exact lo.not_gt (by simpa only [Finset.card_univ,Fintype.card_fin] using hu)
end EAC.ResultI
end
