module
public import DLRSqueeze


/-! Tail -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset

variable {K : ℝ → ℝ} {Γ δ : ℝ} {n : ℕ} {x : SiteX n → ℝ}

def thinP (K : ℝ → ℝ) (δ : ℝ) (x : SiteX n → ℝ) (R τ : ℝ) :=
  ∀ i, (∑ j, if R < |x i - x j| then δ*K (x i-x j) else 0) ≤ τ

theorem thinMesh (g : Grid) (p : Profile K) {τ : ℝ} (t : 0 < τ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ m in atTop, ∀ x : SiteAt g m → ℝ,
      regular (g.step m) x → thinP K (g.step m) x R τ := by
  have := dm_finite p.int p.nn
  have a (m : ℕ) := discrete_fin p (g.pos m)
  obtain ⟨R,u⟩ := char_tight (discrete_char p g) t
  refine ⟨max 1 R,lt_max_of_lt_left one_pos,?_⟩
  filter_upwards [u] with m h
  intro x l i
  have c : variation x (bathMatrix x (g.step m) K) i ≤ discrete (g.step m) K := by
    unfold variation
    apply translated_order p (g.pos m) l
    intro j
    rw [bathMatrix,Matrix.of_apply,abs_of_nonneg (mul_nonneg (g.pos m).le (p.nn _))]
    exact mul_le_mul_of_nonneg_left (p.dec (abs_sub_comm _ _).le) (g.pos m).le
  have z := (ENNReal.toReal_mono (measure_ne_top _ _) (c _)).trans h
  change (variation x (bathMatrix x (g.step m) K) i).real {s | R < |s|} ≤ τ at z
  rw [var_eval] at z
  apply le_trans _ z
  apply sum_le_sum
  intro j _
  simp only [Set.mem_ofPred_eq,bathMatrix,Matrix.of_apply,abs_sub_comm (x j) (x i)]
  split
  · next e =>
    rw [if_pos ((le_max_right _ _).trans_lt e)]
    exact le_abs_self _
  · split; exact abs_nonneg _; exact le_rfl

theorem thinLine (p : Profile K) {τ : ℝ} (t : 0 < τ) :
    ∃ R : ℝ, 0 < R ∧ (∫ u, if R < |u| then K u else 0) ≤ τ := by
  have e : Tendsto (fun m : ℕ => ∫ u, if (m:ℝ) < |u| then K u else 0) atTop (𝓝 0) := by
    conv_rhs => rw [← integral_zero ℝ ℝ (μ:=volume)]
    apply tendsto_integral_of_dominated_convergence K
    · intro m
      exact (p.int.indicator (s:={u | (m:ℝ) < |u|}) (measurableSet_lt measurable_const (show Measurable (fun x : ℝ => |x|) by fun_prop))).1
    · exact p.int
    · intro m
      filter_upwards with u
      split <;> simp [Real.norm_eq_abs,abs_of_nonneg (p.nn _),p.nn]
    · filter_upwards with u
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |u|)] with m h
      rw [if_neg (not_lt.mpr h)]
  obtain ⟨m,r,u⟩ := ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0:ℝ))).and
    (e.eventually (gt_mem_nhds t))).exists
  exact ⟨_,r,u.le⟩

theorem decayFine (a : 0 < Γ) {c : ℝ} (b : 0 < c) (g : Grid) :
    ∀ᶠ m in atTop, 2*g.step m*(Γ-c) ≤ 1-rho Γ (g.step m) := by
  have y : Tendsto (fun m => (Γ-c)*(2*Γ*g.step m+1)) atTop (𝓝 (Γ-c)) := by
    simpa using ((g.fine.const_mul (2*Γ)).add_const 1).const_mul (Γ-c)
  filter_upwards [y.eventually (gt_mem_nhds (show Γ-c < Γ by linarith))] with m h
  let u := g.step m
  have p : 0 < u := g.pos m
  have z := Real.add_one_le_exp (2*Γ*u)
  have k : 0 < 2*Γ*u+1 := by positivity
  change 2*u*(Γ-c) ≤ 1-Real.exp (-2*Γ*u)
  rw [neg_mul,neg_mul,Real.exp_neg]
  apply le_trans _ (sub_le_sub_left (one_div_le_one_div_of_le k z) 1 |>.trans
    (le_of_eq (by rw [one_div])))
  rw [le_sub_comm,div_le_iff₀ k]
  nlinarith only [mul_le_mul_of_nonneg_left h.le p.le]

end Marked
end
end

/-! Ramp -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {K : ℝ → ℝ} {Γ δ : ℝ} {n : ℕ} {x : SiteX n → ℝ} {β τ M η c R T : ℝ}

def rampP (η β : ℝ) (x : SiteX n → ℝ) (i : SiteX n) := min 2 (η + β * |x i|)
def edgeP (δ : ℝ) (K : ℝ → ℝ) (x : SiteX n → ℝ) (i j : SiteX n) :=
  δ^2*K (x i-x j)

theorem rampLip (p : 0 ≤ β) (η : ℝ) (x : SiteX n → ℝ) (i j : SiteX n) :
    rampP η β x j ≤ rampP η β x i + β * |x i-x j| := by
  have h := abs_sub_abs_le_abs_sub (x j) (x i)
  rw [abs_sub_comm (x j)] at h
  unfold rampP
  rcases le_total 2 (η+β*|x i|) with t|t
  · rw [min_eq_left t]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg p (abs_nonneg _)))
  · rw [min_eq_right t]
    apply (min_le_right _ _).trans
    linarith [mul_le_mul_of_nonneg_left h p]

theorem rampEdge (p : Profile K) (u : 0 < δ) (h : regular δ x) (l : 0 < β) (m : 0 < M)
    (a : 0 < η) (z : thinP K δ x M τ) (i : SiteX n) :
    (∑ j, edgeP δ K x i j * (2*rampP η β x j)) ≤
      2*δ*(bu K δ * (rampP η β x i + β*M) + 2*τ) := by
  have v : 0 ≤ rampP η β x i + β*M := by unfold rampP; positivity
  calc
    _ ≤ ∑ j, 2*δ*(δ*K (x i-x j) * (rampP η β x i + β*M) +
        2*(if M < |x i-x j| then δ*K (x i-x j) else 0)) := by
      apply sum_le_sum
      intro j _
      have e := mul_nonneg u.le (p.nn (x i-x j))
      rw [edgeP,show δ^2 * K (x i-x j) * (2*rampP η β x j) =
        2*δ*(δ*K (x i-x j)*rampP η β x j) by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      split
      · apply le_add_of_nonneg_of_le (mul_nonneg e v)
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) e
      · next y =>
        rw [mul_zero,add_zero]
        exact mul_le_mul_of_nonneg_left ((rampLip l.le η x i j).trans
          (add_le_add_right (mul_le_mul_of_nonneg_left (not_lt.mp y) l.le) _)) e
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← sum_mul,← mul_sum _ _ (2:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_right (row_mass p u h i) v)
        (mul_le_mul_of_nonneg_left (z i) (by norm_num))

theorem nearGap (h : regular δ x) (u : 0 < δ) {i j : SiteX n} (l : nearP i j) :
    |x i-x j| = δ := by
  rw [h]
  rcases l with e | e
  · have q : (i.val:ℝ)+1 = j.val := by exact_mod_cast e
    rw [← q,show δ*((i.val:ℝ)-(i.val+1)) = -δ by ring,abs_neg,abs_of_pos u]
  · have q : (j.val:ℝ)+1 = i.val := by exact_mod_cast e
    rw [← q,show δ*((j.val:ℝ)+1-j.val) = δ by ring,abs_of_pos u]

theorem makeBarrier (p : Profile K) (a : 0 < Γ) (u : 0 < δ) (h : regular δ x)
    (l : 0 < β) (m : 0 < M) (v : 0 < η) (w : η ≤ 2) (r : 0 < c)
    (y : 0 < τ) (tiny : 8*τ ≤ c*η) (j : β ≤ τ) (e : Γ*(β*M) ≤ τ)
    (z : thinP K δ x M τ) (b : bu K δ ≤ Γ-2*c)
    (k : 2*δ*(Γ-c) ≤ 1-rho Γ δ) :
    BarrierP (rampP η β x) (rho Γ δ) (β*δ) (4*δ*τ) (edgeP δ K x) := by
  refine ⟨fun i => by unfold rampP; positivity,by positivity,
    fun i j => mul_nonneg (sq_nonneg _) (p.nn _),(rho_range a u).1,?_,by positivity,?_⟩
  · intro i j f
    simpa only [nearGap h u f] using rampLip l.le η x i j
  intro i _
  let F := rampP η β x i
  have fe : η ≤ F := le_min w (le_add_of_nonneg_right (mul_nonneg l.le (abs_nonneg _)))
  have hn := v.le.trans fe
  have i₁ := mul_le_mul_of_nonneg_right b hn
  have i₂ := mul_le_mul_of_nonneg_right (show bu K δ ≤ Γ by linarith) (mul_pos l m).le
  have i₃ : 2*τ + 2*(bu K δ*(F+β*M)+2*τ)+β ≤ 2*(Γ-c)*F := by
    linarith only [i₁,i₂,tiny,j,e,y,mul_le_mul_of_nonneg_left fe r.le]
  have f₁ := mul_le_mul_of_nonneg_left i₃ u.le
  have f₂ := mul_le_mul_of_nonneg_right k hn
  have f₃ := mul_le_mul_of_nonneg_right (rho_range a u).2.le (mul_pos l u).le
  apply (add_le_add_right (rampEdge p u h l m v z i) _).trans
  change _ ≤ F - _*(F+_)
  linarith only [f₁,f₂,f₃]

end Marked
end
end

/-! Choose -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {K : ℝ → ℝ} {Γ δ : ℝ} {n : ℕ} {x : SiteX n → ℝ} {β τ M η c R T : ℝ}

structure RoomP (g : Grid) (Γ : ℝ) (K : ℝ → ℝ) (R η β τ M T : ℝ) : Prop where
  lag : 0 ≤ R
  acc : 0 < η
  slope : 0 < β
  money : 0 < τ
  size : 0 < M
  width : 0 < T
  depth : 2/β + M + 1 < T
  long : R < T
  slow : β*R ≤ η
  tail : (∫ u, if M < |u| then K u else 0) ≤ τ
  grid : ∀ᶠ m in atTop, ∀ x : SiteAt g m → ℝ, regular (g.step m) x →
    thinP K (g.step m) x M τ ∧
    BarrierP (rampP η β x) (rho Γ (g.step m)) (β*g.step m)
      (4*g.step m*τ) (edgeP (g.step m) K x)

theorem thinWider (p : Profile K) (u : 0 < δ) (z : thinP K δ x M τ) (h : M ≤ T) :
    thinP K δ x T τ := by
  intro i
  apply le_trans _ (z i)
  apply sum_le_sum
  intro j _
  split
  · next e => rw [if_pos (h.trans_lt e)]
  · split; exact mul_nonneg u.le (p.nn _);exact le_rfl

theorem roomExists (g : Grid) (a : 0 < Γ) (p : Profile K) (kg : (∫ u, K u) < Γ)
    (r : 0 ≤ R) (v : 0 < η) (w : η ≤ 2) :
    ∃ β τ M T, RoomP g Γ K R η β τ M T := by
  let c := (Γ - ∫ u, K u)/4
  have k : 0 < c := by unfold c; linarith
  let τ := c*η/8
  have y : 0 < τ := by unfold τ; positivity
  obtain ⟨U,s,f⟩ := thinLine p y
  obtain ⟨V,t,b⟩ := thinMesh g p y
  let M := max U V
  have l : 0 < M := lt_max_of_lt_left s
  have i : (∫ u, if M < |u| then K u else 0) ≤ τ := by
    apply le_trans _ f
    have h (x : ℝ) : Integrable (fun u => if x < |u| then K u else 0) :=
      p.int.indicator (s:={u | x < |u|}) (measurableSet_lt measurable_const
        (show Measurable (fun u : ℝ => |u|) by fun_prop))
    apply integral_mono (h M) (h U)
    intro u
    dsimp only
    split
    · next e => rw [if_pos ((le_max_left _ _).trans_lt e)]
    · split;exact p.nn _;exact le_rfl
  let β := min (τ/(1+Γ*M)) (η/(1+R))
  have j : 0 < β := by unfold β; positivity
  have j₁ := (le_div_iff₀ (show 0 < 1+Γ*M by positivity)).mp
    (show β ≤ τ/(1+Γ*M) from min_le_left _ _)
  have j₂ := (le_div_iff₀ (show 0 < 1+R by positivity)).mp
    (show β ≤ η/(1+R) from min_le_right _ _)
  let T := 2/β + M + 2 + R
  refine ⟨β,τ,M,T,r,v,j,y,l,by unfold T; positivity,by unfold T;linarith,
    by unfold T; linarith [show 0 < 2/β by positivity],by linarith,i,?_⟩
  have h : Tendsto (fun m => bu K (g.step m)) atTop (𝓝 (∫ u, K u)) := by
    simpa [bu] using (g.fine.mul_const (K 0)).const_add (∫ u, K u)
  filter_upwards [b,decayFine a k g,h.eventually (gt_mem_nhds
    (show (∫ u, K u) < Γ-2*c by unfold c;linarith))] with m z₁ z₂ z₃
  intro x hx
  have z := thinWider p (g.pos m) (z₁ x hx) (le_max_right U V)
  exact ⟨z,makeBarrier p a (g.pos m) hx j l v w k y (by unfold τ;linarith)
    (by linarith [mul_pos j (mul_pos a l)]) (by linarith) z z₃.le z₂⟩

theorem deepRoom {g : Grid} (p : RoomP g Γ K R η β τ M T) {i : SiteX n}
    (h : rampP η β x i < 2) : |x i| + M + 1 < T := by
  have v : |x i| < 2/β := by
    rw [lt_div_iff₀ p.slope]
    have t := (min_lt_iff.mp h).resolve_left (lt_irrefl _)
    linarith [p.acc]
  linarith [p.depth]

end Marked
end
end

#print Marked.RoomP
#check Marked.thinMesh
#print axioms Marked.thinMesh
#check Marked.thinLine
#print axioms Marked.thinLine
#check Marked.decayFine
#print axioms Marked.decayFine
#check Marked.rampLip
#print axioms Marked.rampLip
#check Marked.rampEdge
#print axioms Marked.rampEdge
#check Marked.nearGap
#print axioms Marked.nearGap
#check Marked.makeBarrier
#print axioms Marked.makeBarrier
#check Marked.thinWider
#print axioms Marked.thinWider
#check Marked.roomExists
#print axioms Marked.roomExists
#check Marked.deepRoom
#print axioms Marked.deepRoom
