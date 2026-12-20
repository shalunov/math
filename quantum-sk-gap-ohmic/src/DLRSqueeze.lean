module
public import DLRTilt


/-! Boundary -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ} {p q : Spins n → ℝ}
variable {S : Finset (SiteX n)} {i j : SiteX n} {F : SiteX n → ℝ}
  {J : SiteX n → SiteX n → Bool → ℝ} {d : ℝ}

def nearP (i j : SiteX n) : Prop := i.val+1 = j.val ∨ j.val+1 = i.val
instance decNearP (i j : SiteX n) : Decidable (nearP i j) := by unfold nearP; infer_instance

def linksP (S : Finset (SiteX n)) (i : SiteX n) := S.filter (nearP i)

theorem linkCount (S : Finset (SiteX n)) (i : SiteX n) : (linksP S i).card ≤ 2 := by
  apply le_trans _ (show (Finset.univ : Finset Bool).card ≤ 2 by decide)
  apply card_le_card_of_injOn (fun j => decide (i.val < j.val)) (fun _ _ => mem_univ _)
  intro x a y b e
  have h := (mem_filter.mp a).2
  have k := (mem_filter.mp b).2
  unfold nearP at h k
  simp only [decide_eq_decide] at e
  apply Fin.ext
  omega

theorem linkLose (S : Finset (SiteX n)) (h : nearP i j) :
    (linksP (S.erase i) j).card ≤ 1 := by
  apply card_le_one.mpr
  intro a e b f
  simp only [linksP,mem_filter,mem_erase,nearP] at e f
  unfold nearP at h
  have r : a.val ≠ i.val := fun y => e.1.1 (Fin.ext y)
  have t : b.val ≠ i.val := fun y => f.1.1 (Fin.ext y)
  apply Fin.ext
  omega

def budgetP (F : SiteX n → ℝ) (S : Finset (SiteX n)) (i : SiteX n) :=
  if i ∈ S then if (linksP S i).card ≤ 1 then F i else 2*F i else 0

theorem budgetRange (l : ∀ i, 0 ≤ F i) (S : Finset (SiteX n)) (i : SiteX n) :
    budgetP F S i ∈ Set.Icc 0 (2*F i) := by
  unfold budgetP
  split_ifs <;> constructor <;> linarith [l i]

variable {r L : ℝ} {B : SiteX n → SiteX n → ℝ}

structure BarrierP (F : SiteX n → ℝ) (r L d : ℝ) (B : SiteX n → SiteX n → ℝ) : Prop where
  nn : ∀ i, 0 ≤ F i
  errorNN : 0 ≤ d
  nnB : ∀ i j, 0 ≤ B i j
  pos : 0 ≤ r
  lip : ∀ i j, nearP i j → F j ≤ F i + L
  small : 0 ≤ L
  pay : ∀ i, F i < 2 → d/2 + ∑ j, B i j * (2*F j) ≤ F i - r*(F i+L)

def priceP (r : ℝ) (B : SiteX n → SiteX n → ℝ) (i j : SiteX n) :=
  (if nearP i j then r else 0) + B i j

theorem budgetStep (g : BarrierP F r L d B) (e : i ∈ S) (w : F i < 2) :
    d/2 + ∑ j, priceP r B i j * budgetP F (S.erase i) j ≤ budgetP F S i := by
  have v : 0 ≤ r*(F i+L) := mul_nonneg g.pos (add_nonneg (g.nn _) g.small)
  have a : (∑ j, (if nearP i j then r else 0)*budgetP F (S.erase i) j) ≤
      ((linksP S i).card:ℝ)*(r*(F i+L)) := by
    have t (j : SiteX n) : (if nearP i j then r else 0)*budgetP F (S.erase i) j =
        if j ∈ linksP S i then r*budgetP F (S.erase i) j else 0 := by
      by_cases z : j ∈ S
      · simp [linksP,z,ite_mul]
      · simp [linksP,z,budgetP]
    simp_rw [t]
    rw [← sum_filter,filter_mem_eq_inter,Finset.univ_inter,← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro j u
    have p := (mem_filter.mp u).2
    have h : j ≠ i := by intro hu; subst j; simp [nearP] at p
    rw [budgetP,if_pos (mem_erase.mpr ⟨h,(mem_filter.mp u).1⟩),if_pos (linkLose S p)]
    exact mul_le_mul_of_nonneg_left (g.lip i j p) g.pos
  have b : (∑ j, B i j * budgetP F (S.erase i) j) ≤ ∑ j, B i j * (2*F j) :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (budgetRange g.nn _ _).2 (g.nnB _ _)
  simp only [priceP,add_mul,sum_add_distrib]
  rw [budgetP,if_pos e]
  split
  · next c =>
    have j : ((linksP S i).card:ℝ) ≤ 1 := by exact_mod_cast c
    linarith only [a,b,g.pay i w,mul_le_mul_of_nonneg_right j v]
  · have j : ((linksP S i).card:ℝ) ≤ 2 := by exact_mod_cast linkCount S i
    have o : 0 ≤ (∑ j, B i j * (2*F j)) :=
      sum_nonneg fun j _ => mul_nonneg (g.nnB _ _) (mul_nonneg (by norm_num) (g.nn _))
    have l := g.pay i w
    have dn : 0 ≤ d := by exact g.errorNN
    linarith only [a,b,l,mul_le_mul_of_nonneg_right j v,o,dn]

theorem compareP (g : BarrierP F r L d B) (k : ∀ i j b, 0 < J i j b)
    (h : ∀ i j, spanP (J i j true) (J i j false) (priceP r B i j)) (S : Finset (SiteX n)) :
    diffP F J d S (budgetP F S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro p q l i
    by_cases e : i ∈ S
    · by_cases w : F i < 2
      · have z (j : SiteX n) : 0 ≤ priceP r B i j :=
          add_nonneg (by split; exact g.pos;exact le_rfl) (g.nnB i j)
        exact (singleStep l e w (ih _ (erase_ssubset e)) (k i) z (h i)).trans (budgetStep g e w)
      · have a := probRange l.lp i
        have b := probRange l.lq i
        rw [budgetP,if_pos e]
        split <;> apply abs_le.mpr <;> constructor <;> linarith [a.1,a.2,b.1,b.2]
    · rw [fixedProb l e,sub_self,abs_zero]
      exact (budgetRange g.nn S i).1

end Marked
end
end

/-! Pair -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ} {p q : Spins n → ℝ}
variable {S : Finset (SiteX n)} {i j : SiteX n} {F : SiteX n → ℝ}
  {J : SiteX n → SiteX n → Bool → ℝ} {d : ℝ}

def seeP (i : SiteX n) (a : Spins n) : ℝ := if a i then 1 else 0
def pairP (p : Spins n → ℝ) (i j : SiteX n) :=
  massP (lockP (lockP p i true) j true) / massP p

theorem lockProduct (l : LiveP (lockP p i true)) (j : SiteX n) :
    pairP p i j = probP p i * probP (lockP p i true) j := by
  rw [pairP,probP,probP,mul_comm,div_mul_div_cancel₀ l.pos.ne']

theorem productDiffP {a b c d x y : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (u : |a-c| ≤ x) (v : |b-d| ≤ y) : |a*b-c*d| ≤ x+y := by
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hb.1,abs_of_nonneg hc.1]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hb.2).trans u)
    ((mul_le_of_le_one_left (abs_nonneg _) hc.2).trans v)

theorem pairStep {r L : ℝ} {B : SiteX n → SiteX n → ℝ}
    (g : BarrierP F r L d B) (k : ∀ i j b, 0 < J i j b)
    (h : ∀ i j, spanP (J i j true) (J i j false) (priceP r B i j))
    (l : FitP univ F J d p q) (w : F i < 2) (j : SiteX n) :
    |pairP p i j - pairP q i j| ≤ 2*F i+2*F j := by
  have m := lockFit l (mem_univ _) w (k i) true
  rw [lockProduct m.lp,lockProduct m.lq]
  exact productDiffP (probRange m.lp j) (probRange l.lq i)
    ((compareP g k h _ l i).trans (budgetRange g.nn _ _).2)
    ((compareP g k h _ m j).trans (budgetRange g.nn _ _).2)

theorem spinSee (a : Spins n) (i : SiteX n) : spin a i = 2*seeP i a - 1 := by
  cases w : a i <;> norm_num [spin,seeP,w]

theorem probMass (p : Spins n → ℝ) (i : SiteX n) :
    (∑ a, p a * seeP i a) = massP (lockP p i true) := by
  simp [massP,lockP,seeP]

theorem pairMass (p : Spins n → ℝ) (i j : SiteX n) :
    (∑ a, p a * (seeP i a * seeP j a)) = massP (lockP (lockP p i true) j true) := by
  unfold massP
  apply sum_congr rfl
  intro a _
  simp only [lockP,seeP]
  split_ifs <;> simp

theorem centeredProb (l : LiveP p) (a : Spins n) (i : SiteX n) :
    centered (fun x => p x/massP p) a i = 2*(seeP i a-probP p i) := by
  simp only [centered,spinSee,probP,mul_sub,mul_one,div_mul_eq_mul_div,
    sum_sub_distrib,← sum_div]
  rw [show (∑ b, p b*(2*seeP i b)) = 2*massP (lockP p i true) by
    rw [← probMass,mul_sum]; apply sum_congr rfl; intros; ring]
  change _ - (_ - massP p / massP p) = _
  rw [div_self l.pos.ne']
  ring

theorem finiteCovP (l : LiveP p) (i j : SiteX n) :
    cov (fun x => p x/massP p) i j = 4*(pairP p i j-probP p i*probP p j) := by
  have x (k : SiteX n) : (∑ a, p a/massP p * seeP k a) = probP p k := by
    simp_rw [div_mul_eq_mul_div,← sum_div,probMass]; rfl
  have y : (∑ a, p a/massP p * (seeP i a*seeP j a)) = pairP p i j := by
    simp_rw [div_mul_eq_mul_div,← sum_div,pairMass]; rfl
  have z : (∑ a, p a/massP p) = 1 := by rw [← sum_div]; exact div_self l.pos.ne'
  simp only [cov,av,centeredProb l]
  have e (a : Spins n) : p a / massP p *
      (2*(seeP i a-probP p i) * (2*(seeP j a-probP p j))) =
      4*((p a/massP p * (seeP i a*seeP j a)) - (p a/massP p * seeP i a)*probP p j -
        (p a/massP p * seeP j a)*probP p i + (p a/massP p)*(probP p i*probP p j)) := by ring
  rw [sum_congr rfl (fun a _ => e a),← mul_sum,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
    ← sum_mul,← sum_mul,← sum_mul,x,x,y,z]
  ring

end Marked
end
end

#print Marked.BarrierP
#check Marked.linkCount
#print axioms Marked.linkCount
#check Marked.linkLose
#print axioms Marked.linkLose
#check Marked.budgetRange
#print axioms Marked.budgetRange
#check Marked.budgetStep
#print axioms Marked.budgetStep
#check Marked.compareP
#print axioms Marked.compareP
#check Marked.lockProduct
#print axioms Marked.lockProduct
#check Marked.productDiffP
#print axioms Marked.productDiffP
#check Marked.pairStep
#print axioms Marked.pairStep
#check Marked.spinSee
#print axioms Marked.spinSee
#check Marked.probMass
#print axioms Marked.probMass
#check Marked.pairMass
#print axioms Marked.pairMass
#check Marked.centeredProb
#print axioms Marked.centeredProb
#check Marked.finiteCovP
#print axioms Marked.finiteCovP
