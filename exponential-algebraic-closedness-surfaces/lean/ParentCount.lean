module
public import Exclusion
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI
open MvPolynomial

variable {K X : Type} [Field K] [Algebra ℂ K] [TopologicalSpace X]
    {n : ℕ} {V : Set (Point n)} {R : Point n → Prop}
    {q : (Point n → ℂ) →ₐ[ℂ] K} {f : (Coord n → ℂ) → ℂ}

def exceptional (V : Set (Point n)) (f : (Coord n → ℂ) → ℂ) :=
  {p ∈ V | f (coords p) = 0}

/-- The actual exceptional locus for a lifting open has dimension at most n-1. -/
theorem exceptional_drop (hc : ClosedG V) (hf : Fold V) (hq : Generic V q)
    (pr : Principal V R f) :
    ClosedG (exceptional V f) ∧ ¬AtLeast (exceptional V f) coords n := by
  have sub : exceptional V f ⊆ V := fun _ hp => hp.1
  have cl : ClosedG (exceptional V f) := by
    refine ⟨fun p hp => hc.1 p (sub hp),fun p ht hz =>
      ⟨hc.2 p ht ?_,hz _ pr.1 (fun _ h => h.2)⟩⟩
    exact fun g hg h0 => hz g hg fun x hx => h0 x (sub hx)
  refine ⟨cl,fun hd => ?_⟩
  have hfold : Fold (exceptional V f) := by
    refine ⟨hd,?_⟩
    rintro ⟨u,hu⟩
    exact hf.2 ⟨u,fun g hg hz => hu g hg fun p hp => hz p (sub hp)⟩
  obtain ⟨p,hp,hne⟩ := pr.2.1
  exact hne (no_growth cl hfold sub hc.1 hq (rank_bound hq hf.2) hp).2

def noCharacter {q : (Point n → ℂ) →ₐ[ℂ] K} (F : fiberRing q) :=
  ∀ i j : ExpIndex n, i ≠ j → ∀ c : ℂ,
    ¬ F ∣ (monomial i 1 - C (algebraMap ℂ (functionField q) c) * monomial j 1)

/-- After clearing monomial denominators the generic equation cannot divide
a constant-character equation. This excludes the binomial exception of (2). -/
theorem avoid_character (hc : ClosedG V) (hf : Free V) (hq : Generic V q)
    {F : fiberRing q} (he : ∀ H, fiberEval q H = 0 ↔ F ∣ H) : noCharacter (q := q) F := by
  intro i j ne c hd
  let P : MvPolynomial (Coord n) ℂ :=
    rename Sum.inr (monomial i 1 - C c * monomial j 1)
  have hP : aeval (liftCoord q) P =
      monomial i 1 - C (algebraMap ℂ (functionField q) c) * monomial j 1 := by
    simp only [P,aeval_rename,map_sub,map_mul,aeval_C,aeval_monomial,
      IsScalarTower.algebraMap_apply ℂ (functionField q) (fiberRing q)]
    simp [liftCoord, MvPolynomial.algebraMap_eq, monomial_eq]
  have hz : q (fun p => eval (coords p) P) = 0 := by
    have h := (he _).mpr hd
    rw [← hP,comp_aeval_apply] at h
    simpa only [q_eval,eval_lift] using h
  obtain ⟨p,hp,hne⟩ := (hf (asRow i - asRow j)
    (sub_ne_zero.mpr (asRow_inj.ne ne)) c).2
  have h := hq.2 _ (poly_eval P) hz p hp
  have ht := hc.1 p hp
  have hv (l : ExpIndex n) :
      eval (coords p) (rename Sum.inr (monomial l (1:ℂ))) =
        ∏ k ∈ l.support, p.2 k ^ l k := by
    simp [eval_rename,eval_monomial,Finsupp.prod,coords]
  have h' : (∏ k ∈ i.support, p.2 k ^ i k) = c * ∏ k ∈ j.support, p.2 k ^ j k := by
    rw [← hv i,← hv j]
    simpa only [P,map_sub,map_mul,rename_C,eval_C,sub_eq_zero] using h
  have hj : chi (asRow j) p.2 = ∏ k ∈ j.support, p.2 k ^ j k := by
    simpa [chi,lin] using restore_monomial j j ht
  apply hne
  apply mul_right_cancel₀ (show chi (asRow j) p.2 ≠ 0 from
    Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (ht k))
  rw [restore_monomial i j ht,hj,h']
/-- The fixed support-relative height, in coordinates generating U. -/
def supportBox {q : (Point n → ℂ) →ₐ[ℂ] K} (F : fiberRing q) (i : ExpIndex n)
    (m : ℕ) (B : ℝ) (x : Vec n) : Prop :=
  (∀ j ∈ F.support, ‖lin (asRow j - asRow i) x‖ ≤ B) ∧ ‖x‖ ≤ B^m

/-- Fourth powers avoid real fractional-power conventions. This is the
exponent 3/4 from the second bound in the printed count with ε = 1/4. -/
def quarterBound {q : (Point n → ℂ) →ₐ[ℂ] K} (E : Set (Point n))
    (F : fiberRing q) (i : ExpIndex n) (m : ℕ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B → ∀ s : Finset (Vec n),
    (∀ x ∈ s, supportBox (q := q) F i m B x ∧ graph x ∈ E) →
    (s.card : ℝ)^4 ≤ C*B^3

variable {M : FunctionCurve X (functionField q) (addValue q)} {F G : fiberRing q}

/-- Simultaneous roots specialize into the actual exceptional locus. -/
theorem Collision.both (h : Collision V f q M F G) (hc : ClosedG V) (a : X) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), M.atGraph F (M.u a z) = 0 → M.atGraph G (M.u a z) = 0 →
      graph (M.point (M.u a z)) ∈ exceptional V f := by
  obtain ⟨P,hP,hG⟩ := h.fromOpen
  have H := M.specialize a P
  rw [M.atGerm_eq] at H
  have he := (Germ.coe_eq.mp H).and (M.localize a hc h.gen h.equations)
  rw [← M.at_zero a,eventually_map] at he
  filter_upwards [he] with z hz
  intro h1 h2
  refine ⟨hz.2 _ (expo_torus _) h1,?_⟩
  rw [hP]
  rw [hG] at h2
  exact (congrFun hz.1 (expo _)).symm.trans h2

/-- An omitted lift contradicts the support-relative estimate for one
fixed equation and one fixed polynomial height of the other coordinates. -/
theorem Collision.violates (h : Collision V f q M F G) (hc : ClosedG V) :
    ∃ i ∈ F.support, ∃ m : ℕ, 0 < m ∧ ¬ quarterBound (q := q) (exceptional V f) F i m := by
  classical
  obtain ⟨a,⟨d,hd,⟨i,hi,hs⟩,c,hc',hm⟩,_⟩ := h.roots
  choose b hb using fun j : F.support => hs j j.property
  obtain ⟨D,hD,h₁⟩ := leading_box
    (f := fun j : F.support => fun z => lin (asRow j.val - asRow i) (M.point (M.u a z))) hb
  obtain ⟨m,L,hL,h₂⟩ := meromorphic_box (f := fun j z => M.point (M.u a z) j)
    (fun j => M.mer a (addValue q j))
  let K' := max D L
  have hDK : D ≤ K' := le_max_left _ _
  have hLK : L ≤ K' := le_max_right _ _
  have hK := hD.trans hDK
  refine ⟨i,hi,m+1,Nat.succ_pos _,?_⟩
  rintro ⟨C,hC,H⟩
  obtain ⟨T,ht,h1,h2,hp,ht2,htc⟩ :=
    (hm.and (h₁.and (h₂.and ((annulus_event (h.both hc a)).and
      ((eventually_ge_atTop 2).and (eventually_gt_atTop (C*K'^3/c^4))))))).exists
  obtain ⟨s,⟨hinj,hz⟩,hs⟩ := ht
  have ht1 : 1 ≤ T := by linarith
  have ht0 : 0 < T := zero_lt_one.trans_le ht1
  let B := K'*T^d
  have htB : T ≤ B := (le_self_pow₀ ht1 hd.ne').trans (le_mul_of_one_le_left (by positivity) hK)
  have hLB : L ≤ B := hLK.trans (le_mul_of_one_le_right (zero_le_one.trans hK) (one_le_pow₀ ht1))
  have upper := H B (ht2.trans htB) (s.image (fun w => M.point (M.u a w⁻¹))) (by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hl,hu,hf,hg⟩ := hz w hw
    refine ⟨⟨fun j hj => (h1 w hl hu ⟨j,hj⟩).trans
        (mul_le_mul_of_nonneg_right hDK (pow_nonneg ht0.le d)),
      (pi_norm_le_iff_of_nonneg (pow_nonneg (ht0.le.trans htB) _)).mpr ?_⟩,hp w hl hf hg⟩
    intro j
    rw [pow_succ']
    exact (h2 w hl hu j).trans
      (mul_le_mul hLB (pow_le_pow_left₀ ht0.le htB _) (by positivity) (ht0.le.trans htB)))
  rw [Finset.card_image_iff.mpr hinj] at upper
  have hcT : C*K'^3 < T^d*c^4 :=
    (div_lt_iff₀ (by positivity : 0 < c^4)).mp (htc.trans_le (le_self_pow₀ ht1 hd.ne'))
  have hlt : C*B^3 < (c*T^d)^4 := by
    calc
      _ = C*K'^3*(T^d)^3 := by dsimp [B]; ring
      _ < T^d*c^4*(T^d)^3 := mul_lt_mul_of_pos_right hcT (by positivity)
      _ = _ := by ring
  exact (not_lt_of_ge ((pow_le_pow_left₀ (by positivity) hs 4).trans upper)) hlt
end EAC.ResultI
end
