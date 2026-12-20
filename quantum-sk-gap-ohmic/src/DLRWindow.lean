module
public import DLRMargin


/-! Chain -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {K : ℝ → ℝ} {Γ δ : ℝ} {n : ℕ} {x : SiteX n → ℝ} {β τ M η c R T : ℝ}

def freeP (r : ℝ) (a : Spins n) := ∏ j : Fin n, step r (a j.castSucc) (a j.succ)
def nnP (r : ℝ) (i j : SiteX n) (b : Bool) := if nearP i j then stepOdds r b else 1

theorem bondSite (i j : SiteX n) (w : ℝ) :
    (∏ e : Fin n, if e.castSucc = i ∧ e.succ = j then w else 1) =
      if i.val+1=j.val then w else 1 := by
  split
  · next h =>
    let u : Fin n := ⟨i.val,by omega⟩
    have a : u.castSucc = i := Fin.ext rfl
    have b : u.succ = j := Fin.ext h
    rw [prod_eq_single_of_mem u (mem_univ _),if_pos ⟨a,b⟩]
    intro e _ r
    exact if_neg fun z => r (Fin.ext (congrArg (@Fin.val (n+1)) z.1))
  · next h =>
    exact prod_eq_one fun e _ => if_neg fun z => h (by rw [← z.1,← z.2];rfl)

theorem bondAll (i j : SiteX n) (r : ℝ) (b : Bool) :
    nnP r i j b = ∏ e : Fin n,
      ((if e.castSucc = i ∧ e.succ = j then stepOdds r b else 1) *
        (if e.castSucc = j ∧ e.succ = i then stepOdds r b else 1)) := by
  rw [prod_mul_distrib,bondSite,bondSite,nnP]
  by_cases h : i.val + 1 = j.val
  · have z : j.val + 1 ≠ i.val := by omega
    simp [nearP,h,z]
  · simp [nearP,h]

theorem stepSwap (r : ℝ) (a b : Bool) : step r a b = step r b a := by unfold step;ring

theorem freePosP {r : ℝ} (h : r ∈ Set.Ico (0:ℝ) 1) (a : Spins n) : 0 < freeP r a :=
  prod_pos fun _ _ => step_pos h _ _

theorem freeFlip {r : ℝ} (h : r ∈ Set.Ico (0:ℝ) 1) (a : Spins n) (i : SiteX n)
    (u : a i = false) :
    freeP r (changeP i a) = freeP r a * ∏ j, nnP r i j (a j) := by
  simp_rw [bondAll]
  rw [Finset.prod_comm,freeP,freeP,← prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  have ne : e.castSucc ≠ e.succ := by intro o; have t := congrArg Fin.val o; simp at t
  rw [prod_mul_distrib,changeVal,changeVal]
  by_cases l : e.castSucc = i
  · subst i
    simp [ne.symm,u]
    exact (mul_div_cancel₀ _ (step_pos h _ _).ne').symm
  by_cases v : e.succ = i
  · subst i
    simp [l,u]
    rw [stepSwap r (a e.castSucc) true,stepSwap r (a e.castSucc) false]
    exact (mul_div_cancel₀ _ (step_pos h _ _).ne').symm
  simp [l,v]

end Marked
end
end

/-! Action -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {K : ℝ → ℝ} {Γ δ : ℝ} {n : ℕ} {x : SiteX n → ℝ} {β τ M η c R T : ℝ}

def actP (δ : ℝ) (K : ℝ → ℝ) (x f y : SiteX n → ℝ) :=
  δ*(∑ i, y i * f i) + δ^2/2*(∑ i, ∑ j, y i * K (x i-x j) * y j)

def jumpRow (δ : ℝ) (K : ℝ → ℝ) (x f y : SiteX n → ℝ) (i : SiteX n) :=
  2*δ*f i + 2*δ^2*(K 0 + ∑ j, K (x i-x j) * y j)

theorem kernelSym (p : Profile K) (u v : ℝ) : K (u-v) = K (v-u) :=
  le_antisymm (p.dec (abs_sub_comm _ _).le) (p.dec (abs_sub_comm _ _).le)

theorem actMove (p : Profile K) (δ : ℝ) (x f y z : SiteX n → ℝ) (i : SiteX n)
    (l : ∀ j, z j = y j + if i = j then 2 else 0) :
    actP δ K x f z = actP δ K x f y + jumpRow δ K x f y i := by
  have t (u : SiteX n → ℝ) : ∑ j, z j*u j = (∑ j, y j*u j)+2*u i := by
    simp only [l,add_mul,ite_mul,zero_mul,sum_add_distrib,Fintype.sum_ite_eq]
  have a (v w : SiteX n → ℝ) :
      (∑ j, ∑ k, v j*K (x j-x k)*w k) = ∑ j, v j*(∑ k, K (x j-x k)*w k) := by
    simp_rw [mul_sum,mul_assoc]
  have b (v : SiteX n → ℝ) :
      (∑ j, ∑ k, z j*K (x j-x k)*v k) =
        (∑ j, ∑ k, y j*K (x j-x k)*v k) + 2*∑ k, K (x i-x k)*v k := by
    rw [a,a,t]
  have w : (∑ j, ∑ k, y j*K (x j-x k)*z k) =
      ∑ j, ∑ k, z j*K (x j-x k)*y k := by
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    rw [kernelSym p]
    ring
  have q : (∑ k, K (x i-x k)*z k) = (∑ k, K (x i-x k)*y k) + 2*K 0 := by
    simpa only [sub_self,mul_comm (z _) _,mul_comm (y _) _] using t (fun k => K (x i-x k))
  rw [actP,actP,t,b,w,b,q,jumpRow]
  ring

def commonP (Γ δ : ℝ) (K : ℝ → ℝ) (x : SiteX n → ℝ) (i j : SiteX n) (b : Bool) :=
  nnP (rho Γ δ) i j b * Real.exp (2*edgeP δ K x i j * sg b)

theorem commonPos (a : 0 < Γ) (u : 0 < δ) (K : ℝ → ℝ) (x : SiteX n → ℝ)
    (i j : SiteX n) (b : Bool) : 0 < commonP Γ δ K x i j b := by
  have h := step_pos (rho_range a u)
  exact mul_pos (by unfold nnP stepOdds;split; exact div_pos (h _ _) (h _ _);exact one_pos)
    (Real.exp_pos _)

theorem commonSpan (p : Profile K) (a : 0 < Γ) (u : 0 < δ) (x : SiteX n → ℝ)
    (i j : SiteX n) : spanP (commonP Γ δ K x i j true) (commonP Γ δ K x i j false)
      (priceP (rho Γ δ) (edgeP δ K x) i j) := by
  have h := rho_range a u
  have v : spanP (nnP (rho Γ δ) i j true) (nnP (rho Γ δ) i j false)
      (if nearP i j then rho Γ δ else 0) := by
    unfold nnP;split;exact spanStep h;exact spanRefl _
  have c : 0 ≤ edgeP δ K x i j := mul_nonneg (sq_nonneg _) (p.nn _)
  have w := spanExp (2*edgeP δ K x i j * sg true) (2*edgeP δ K x i j * sg false)
  rw [show |2*edgeP δ K x i j * sg true - 2*edgeP δ K x i j * sg false|/4 =
     edgeP δ K x i j by simp [sg];rw [abs_of_nonneg (by linarith)];ring] at w
  exact spanMul v w (Real.exp_pos _) (by unfold nnP stepOdds;split
                                         · exact div_pos (step_pos h _ _) (step_pos h _ _)
                                         · exact one_pos)

def biasP (δ h : ℝ) (K : ℝ → ℝ) := Real.exp (2*δ*h+2*δ^2*K 0)

theorem commonLaw (Γ δ h : ℝ) (K : ℝ → ℝ) (x : SiteX n → ℝ) (i : SiteX n) (a : Spins n) :
    (∏ j, commonP Γ δ K x i j (a j)) * biasP δ h K =
      (∏ j, nnP (rho Γ δ) i j (a j)) *
        Real.exp (jumpRow δ K x (fun _ => h) (spin a) i) := by
  rw [show (∏ j, commonP Γ δ K x i j (a j)) = (∏ j, nnP (rho Γ δ) i j (a j)) *
    (∏ j, Real.exp (2 * edgeP δ K x i j * sg (a j))) from prod_mul_distrib]
  rw [← Real.exp_sum,biasP,mul_assoc,← Real.exp_add]
  congr 2
  have l : (∑ j, 2*edgeP δ K x i j*sg (a j)) =
      2*δ^2*∑ j, K (x i-x j)*spin a j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    change 2*(δ^2*_)*spin a j = _
    ring
  rw [l,jumpRow]
  ring

end Marked
end
end

/-! Open -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {K : ℝ → ℝ} {Γ δ : ℝ} {n : ℕ} {x : SiteX n → ℝ} {β τ M η c R T : ℝ}

def pinsP (l r : SiteX n) (b c : Bool) (a : Spins n) : ℝ :=
  if a l = b ∧ a r = c then 1 else 0

def maskP (T : ℝ) (x : SiteX n → ℝ) (a : Spins n) (j : SiteX n) :=
  if |x j| ≤ T then spin a j else 0

def winP (Γ δ h : ℝ) (K : ℝ → ℝ) (x : SiteX n → ℝ) (T : ℝ) (f : ℝ → ℝ)
    (l r : SiteX n) (b c : Bool) (a : Spins n) :=
  freeP (rho Γ δ) a * (pinsP l r b c a *
    Real.exp (actP δ K x (fun j => h + f (x j)) (maskP T x a)))

theorem winLive (a : 0 < Γ) (u : 0 < δ) (h : ℝ) (K : ℝ → ℝ) (x : SiteX n → ℝ)
    (T : ℝ) (f : ℝ → ℝ) {l r : SiteX n} (e : l ≠ r) (b c : Bool) :
    LiveP (winP Γ δ h K x T f l r b c) := by
  let z : Spins n := fun i => if i = l then b else c
  apply liveOf (a:=z)
  · intro v
    have p := freePosP (rho_range a u) v
    unfold winP pinsP
    split <;> positivity
  · have p := freePosP (rho_range a u) z
    rw [winP,pinsP,if_pos (by simp [z,e.symm])]
    positivity

theorem openLive (a : 0 < Γ) (u : 0 < δ) (h : ℝ) (K : ℝ → ℝ) (x : SiteX n → ℝ) :
    LiveP (Transfer.weight Γ δ h K x) :=
  ⟨fun b => (weight_pos a u h K x b).le,
    sum_pos (fun b _ => weight_pos a u h K x b) univ_nonempty⟩

theorem spinMove (z : Spins n) (i : SiteX n) (w : z i = false) (j : SiteX n) :
    spin (changeP i z) j = spin z j + if i = j then 2 else 0 := by
  by_cases e : i = j
  · subst j;norm_num [spin,changeVal,w]
  · simp [spin,changeVal,e,Ne.symm e]

theorem openForm (Γ δ h : ℝ) (K : ℝ → ℝ) (x : SiteX n → ℝ) (z : Spins n) :
    Transfer.weight Γ δ h K x z =
      freeP (rho Γ δ) z * Real.exp (actP δ K x (fun _ => h) (spin z)) := by
  rw [actP,← sum_mul,mul_comm (∑ i, spin z i),← mul_assoc]
  rfl

theorem ratioOdds (p : Profile K) (a : 0 < Γ) (u : 0 < δ) (h : ℝ) (x : SiteX n → ℝ)
    {d : ℝ} (i : SiteX n) (f : SiteX n → ℝ) (y : Spins n → SiteX n → ℝ)
    (g : Spins n → ℝ) (o : ∀ z, 0 ≤ g z) (same : ∀ z, g (changeP i z) = g z)
    (stepY : ∀ z : Spins n, z i = false → ∀ j, y (changeP i z) j =
      y z j + if i = j then 2 else 0)
    (b : ∀ z, |jumpRow δ K x f (y z) i - jumpRow δ K x (fun _ => h) (spin z) i| ≤ d) :
    oddsP (fun z => freeP (rho Γ δ) z * (g z * Real.exp (actP δ K x f (y z))))
      i (commonP Γ δ K x) d (biasP δ h K) := by
  intro z e
  let v := freeP (rho Γ δ) z * (g z * Real.exp (actP δ K x f (y z))) *
    ∏ j, nnP (rho Γ δ) i j (z j)
  have nn : 0 ≤ v := by
    have t := rho_range a u
    exact mul_nonneg (mul_nonneg (freePosP t z).le (mul_nonneg (o _) (Real.exp_pos _).le))
      (prod_nonneg fun j _ => by unfold nnP stepOdds; split
                                 · exact (div_pos (step_pos t _ _) (step_pos t _ _)).le
                                 · exact zero_le_one)
  dsimp only
  rw [freeFlip (rho_range a u) z i e,same,actMove p _ _ _ _ _ _ (stepY z e),Real.exp_add]
  let A := jumpRow δ K x f (y z) i
  let B := jumpRow δ K x (fun _ => h) (spin z) i
  have m (s : ℝ) : freeP (rho Γ δ) z * (g z * Real.exp (actP δ K x f (y z))) *
      (∏ j, commonP Γ δ K x i j (z j)) * (biasP δ h K * Real.exp s) =
      v * Real.exp (B+s) := by
    rw [mul_assoc,← mul_assoc (∏ j, _),commonLaw,Real.exp_add]
    unfold v B
    ring
  rw [m,m]
  have w := abs_le.mp (b z)
  change -d ≤ A-B ∧ A-B ≤ d at w
  have q : freeP (rho Γ δ) z * (∏ j, nnP (rho Γ δ) i j (z j)) *
      (g z * (Real.exp (actP δ K x f (y z))*Real.exp A)) = v * Real.exp A := by unfold v; ring
  rw [q]
  exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) nn,
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) nn⟩

theorem openOdds (p : Profile K) (a : 0 < Γ) (u : 0 < δ) (h : ℝ) (x : SiteX n → ℝ)
    {d : ℝ} (t : 0 ≤ d) (i : SiteX n) :
    oddsP (Transfer.weight Γ δ h K x) i (commonP Γ δ K x) d (biasP δ h K) := by
  have w := ratioOdds p a u h x i (fun _ => h) spin (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => rfl) (fun z => spinMove z i) (d:=d) (by simpa)
  rw [show Transfer.weight Γ δ h K x = fun z => freeP (rho Γ δ) z *
    (1 * Real.exp (actP δ K x (fun _ => h) (spin z))) by funext z; rw [one_mul,openForm]]
  exact w

end Marked
end
end

/-! Window -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {K : ℝ → ℝ} {Γ δ : ℝ} {n : ℕ} {x : SiteX n → ℝ} {β τ M η c R T : ℝ}

theorem missingTail (p : Profile K) (u : 0 < δ) (z : thinP K δ x M τ)
    {i : SiteX n} (k : |x i|+M < T) (a : Spins n) :
    |δ*((∑ j, K (x i-x j)*maskP T x a j) - ∑ j, K (x i-x j)*spin a j)| ≤ τ := by
  rw [← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (z i)
  apply sum_le_sum
  intro j _
  have w := p.nn (x i-x j)
  rw [maskP]
  split
  · rw [sub_self,mul_zero,abs_zero]
    split;exact mul_nonneg u.le w; exact le_rfl
  · next h =>
    have v := abs_sub_abs_le_abs_sub (x j) (x i)
    rw [abs_sub_comm (x j)] at v
    rw [if_pos (by linarith : M < |x i-x j|),mul_zero,zero_sub,mul_neg,abs_neg,← mul_assoc,
      abs_mul,abs_of_nonneg (mul_nonneg u.le w)]
    simp [spin,apply_ite abs]

theorem winOdds (p : Profile K) (a : 0 < Γ) (u : 0 < δ) (h : ℝ)
    (z : thinP K δ x M τ) {f : ℝ → ℝ} {l r i : SiteX n} (b c : Bool)
    (k : |x i|+M < T) (e : |x i| ≤ T) (il : l ≠ i) (ir : r ≠ i)
    (small : |f (x i)| ≤ τ) :
    oddsP (winP Γ δ h K x T f l r b c) i (commonP Γ δ K x) (4*δ*τ) (biasP δ h K) := by
  apply ratioOdds p a u h x i (fun j => h+f (x j)) (maskP T x) (pinsP l r b c)
  · intro q; unfold pinsP; split <;> norm_num
  · intro q; simp [pinsP,changeVal,il,ir]
  · intro q w j
    by_cases v : i = j
    · subst j;rw [maskP,maskP,if_pos e,if_pos e,spinMove q i w]
    · simp [maskP,spinMove q i w,v]
  intro q
  have j := missingTail p u z k q
  unfold jumpRow
  have s := abs_le.mp small
  have t := abs_le.mp j
  apply abs_le.mpr
  constructor <;> linarith only [mul_le_mul_of_nonneg_left s.1 u.le,
    mul_le_mul_of_nonneg_left s.2 u.le,mul_le_mul_of_nonneg_left t.1 u.le,
    mul_le_mul_of_nonneg_left t.2 u.le]

def defectP (p q : Spins n → ℝ) (i j : SiteX n) (η : ℝ) :=
  |probP p i - probP q i| ≤ 4*η ∧ |probP p j - probP q j| ≤ 4*η ∧
    |pairP p i j - pairP q i j| ≤ 8*η

theorem windowEstimate (p : Profile K) (a : 0 < Γ) (h : ℝ) {g : Grid}
    (s : RoomP g Γ K R η β τ M T) (small : η < 1) :
    ∀ᶠ m in atTop, ∀ x : SiteAt g m → ℝ, regular (g.step m) x →
    ∀ (l r : SiteAt g m), l ≠ r → T ≤ |x l| + 1 → T ≤ |x r| + 1 →
    ∀ f : ℝ → ℝ, (∀ t, |t|+M < T → |f t| ≤ τ) →
    ∀ (b c : Bool) (i j : SiteAt g m), |x i| ≤ R → |x j| ≤ R →
    defectP (Transfer.weight Γ (g.step m) h K x)
      (winP Γ (g.step m) h K x T f l r b c) i j η := by
  filter_upwards [s.grid] with m z
  intro x reg l r ne left right f hh b c i j y₁ y₂
  obtain ⟨u,v⟩ := z x reg
  have d := g.pos m
  have k := commonPos a d K x
  have o := commonSpan p a d x
  have w : FitP univ (rampP η β x) (commonP Γ (g.step m) K x) (4*g.step m*τ)
      (Transfer.weight Γ (g.step m) h K x)
      (winP Γ (g.step m) h K x T f l r b c) := by
    refine ⟨openLive a d h K x,winLive a d h K x T f ne b c,by simp,?_⟩
    intro t _ e
    have depth := deepRoom s e
    have narrow : |x t|+M < T := by linarith
    have il : l ≠ t := by intro y;rw [y] at left;linarith [s.size]
    have ir : r ≠ t := by intro y;rw [y] at right;linarith [s.size]
    exact ⟨_,Real.exp_pos _,openOdds p a d h x v.errorNN t,
      winOdds p a d h u b c narrow (by linarith [s.size]) il ir (hh _ narrow)⟩
  have z₀ (t : SiteAt g m) (e : |x t| ≤ R) : rampP η β x t ≤ 2*η := by
    apply (min_le_right _ _).trans
    linarith [mul_le_mul_of_nonneg_left e s.slope.le,s.slow]
  have z₁ := z₀ i y₁
  have z₂ := z₀ j y₂
  have q₁ := (compareP v k o _ w i).trans (budgetRange v.nn _ _).2
  have q₂ := (compareP v k o _ w j).trans (budgetRange v.nn _ _).2
  have q₃ := pairStep v k o w (i:=i) (by linarith) j
  exact ⟨by linarith only [q₁,z₁],by linarith only [q₂,z₂],by linarith only [q₃,z₁,z₂]⟩

end Marked
end
end


#check Marked.bondSite
#print axioms Marked.bondSite
#check Marked.bondAll
#print axioms Marked.bondAll
#check Marked.stepSwap
#print axioms Marked.stepSwap
#check Marked.freePosP
#print axioms Marked.freePosP
#check Marked.freeFlip
#print axioms Marked.freeFlip
#check Marked.kernelSym
#print axioms Marked.kernelSym
#check Marked.actMove
#print axioms Marked.actMove
#check Marked.commonPos
#print axioms Marked.commonPos
#check Marked.commonSpan
#print axioms Marked.commonSpan
#check Marked.commonLaw
#print axioms Marked.commonLaw
#check Marked.winLive
#print axioms Marked.winLive
#check Marked.openLive
#print axioms Marked.openLive
#check Marked.spinMove
#print axioms Marked.spinMove
#check Marked.openForm
#print axioms Marked.openForm
#check Marked.ratioOdds
#print axioms Marked.ratioOdds
#check Marked.openOdds
#print axioms Marked.openOdds
#check Marked.missingTail
#print axioms Marked.missingTail
#check Marked.winOdds
#print axioms Marked.winOdds
#check Marked.windowEstimate
#print axioms Marked.windowEstimate
