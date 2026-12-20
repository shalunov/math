module
public import DLRContrast


/-! Cube -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ}
variable {p q : Spins n → ℝ}

def massP (p : Spins n → ℝ) := ∑ a, p a
structure LiveP (p : Spins n → ℝ) : Prop where
  nn : ∀ a, 0 ≤ p a
  pos : 0 < massP p

def lockP (p : Spins n → ℝ) (i : SiteX n) (b : Bool) : Spins n → ℝ := fun a => if a i = b then p a else 0
def probP (p : Spins n → ℝ) (i : SiteX n) := massP (lockP p i true) / massP p
def reP (p : Spins n → ℝ) (s : SiteX n → Bool → ℝ) (E : Finset (SiteX n)) : Spins n → ℝ :=
  fun a => p a * ∏ j ∈ E, s j (a j)
def multP (p : Spins n → ℝ) (i : SiteX n) (v : Bool → ℝ) : Spins n → ℝ := fun a => p a * v (a i)

theorem massPlus (p : Spins n → ℝ) (i : SiteX n) :
    massP (lockP p i true) + massP (lockP p i false) = massP p := by
  unfold massP lockP
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  cases e : a i <;> simp

theorem lockNN (l : LiveP p) (i : SiteX n) (b : Bool) : 0 ≤ massP (lockP p i b) :=
  sum_nonneg fun a _ => by unfold lockP; split; exact l.nn _; exact le_rfl

theorem liveConfig (l : LiveP p) : ∃ a, 0 < p a := by
  by_contra! h
  exact l.pos.not_ge (sum_nonpos (fun a _ => h a))

theorem liveOf {a : Spins n} (l : ∀ b, 0 ≤ p b) (h : 0 < p a) : LiveP p :=
  ⟨l,h.trans_le (single_le_sum (f:=p) (fun b _ => l b) (mem_univ _))⟩

theorem multLive (l : LiveP p) (i : SiteX n) {v : Bool → ℝ} (h : ∀ b, 0 < v b) :
    LiveP (multP p i v) := by
  obtain ⟨a,k⟩ := liveConfig l
  exact liveOf (fun b => mul_nonneg (l.nn b) (h _).le) (a:=a) (mul_pos k (h _))

theorem multMass (p : Spins n → ℝ) (i : SiteX n) (v : Bool → ℝ) :
    massP (multP p i v) = massP (lockP p i true)*v true + massP (lockP p i false)*v false := by
  unfold massP multP lockP
  rw [sum_mul,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  cases e : a i <;> simp

theorem multProb (p : Spins n → ℝ) (i : SiteX n) (v : Bool → ℝ) :
    probP (multP p i v) i = massP (lockP p i true)*v true / massP (multP p i v) := by
  unfold probP massP multP lockP
  congr 1
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  cases e : a i <;> simp [e]

theorem probRange (l : LiveP p) (i : SiteX n) : probP p i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (lockNN l _ _) l.pos.le,(div_le_iff₀ l.pos).mpr (by
    rw [one_mul]; linarith [massPlus p i,lockNN l i false])⟩

theorem responseP (l : LiveP p) (i : SiteX n) {v : Bool → ℝ} (h : ∀ b, 0 < v b)
    {t : ℝ} (r : 0 < t) :
    splitP (massP (multP p i v)/massP p) t = splitP (v false) t +
      (splitP (v true) t - splitP (v false) t)*probP (multP p i (fun b => v b+t)) i := by
  let w := fun b => v b+t
  have a : massP (multP p i w) = massP (multP p i v) + t*massP p := by
    rw [multMass,multMass,← massPlus p i]
    unfold w
    ring
  change _ = _ + _ * probP (multP p i w) i
  rw [multProb,a]
  have e := l.pos
  have f := (multLive l i h).pos
  have k := h true
  have g := h false
  unfold splitP w
  rw [show massP (multP p i v)/massP p + t =
      (massP (multP p i v) + t*massP p)/massP p by field_simp]
  field_simp
  rw [multMass,← massPlus p i]
  ring

theorem jumpP (l : LiveP p) (j : LiveP q) (i : SiteX n) {v : Bool → ℝ} (h : ∀ b, 0 < v b)
    {u c : ℝ} (e : 0 ≤ c) (z : spanP (v true) (v false) c)
    (k : ∀ w, (∀ b, 0 < w b) → |probP (multP p i w) i - probP (multP q i w) i| ≤ u) :
    spanP (massP (multP p i v)/massP p) (massP (multP q i v)/massP q) (c*u) := by
  intro t a
  rw [responseP l i h a,responseP j i h a,add_sub_add_left_eq_sub,← mul_sub,abs_mul]
  exact mul_le_mul (z t a) (k _ (fun b => add_pos (h b) a)) (abs_nonneg _) e

end Marked
end
end

/-! Fit -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ} {p q : Spins n → ℝ}
variable {S : Finset (SiteX n)} {i j : SiteX n} {F : SiteX n → ℝ}
  {J : SiteX n → SiteX n → Bool → ℝ} {d : ℝ}

def changeP (i : SiteX n) : Equiv.Perm (Spins n) where
  toFun a j := if j = i then !(a j) else a j
  invFun a j := if j = i then !(a j) else a j
  left_inv a := by funext j; by_cases e : j = i <;> simp [e]
  right_inv a := by funext j; by_cases e : j = i <;> simp [e]

theorem changeVal (i : SiteX n) (a : Spins n) (j : SiteX n) :
    changeP i a j = if j = i then !(a j) else a j := rfl

def oddsP (p : Spins n → ℝ) (i : SiteX n) (J : SiteX n → SiteX n → Bool → ℝ)
    (d H : ℝ) :=
  ∀ a : Spins n, a i = false →
    let u := p a * ∏ j, J i j (a j)
    u * (H*Real.exp (-d)) ≤ p (changeP i a) ∧ p (changeP i a) ≤ u * (H*Real.exp d)

structure FitP (S : Finset (SiteX n)) (F : SiteX n → ℝ)
    (J : SiteX n → SiteX n → Bool → ℝ) (d : ℝ) (p q : Spins n → ℝ) : Prop where
  lp : LiveP p
  lq : LiveP q
  fixed : ∀ i, i ∉ S → ∃ b : Bool, ∀ a : Spins n, a i ≠ b → p a = 0 ∧ q a = 0
  interior : ∀ i ∈ S, F i < 2 → ∃ H, 0 < H ∧ oddsP p i J d H ∧ oddsP q i J d H

theorem multOdds {v : Bool → ℝ} {H : ℝ} (h : oddsP p i J d H) (a : ∀ b, 0 < v b)
    (j : SiteX n) : oddsP (multP p j v) i J d (H * if j = i then v true/v false else 1) := by
  intro x e
  obtain ⟨l,r⟩ := h x e
  dsimp only [multP]
  rw [changeVal]
  by_cases k : j = i
  · subst j
    simp only [ite_true,e,Bool.not_false]
    have z := a false
    constructor
    · convert! mul_le_mul_of_nonneg_right l (a true).le using 1
      field_simp
    · convert! mul_le_mul_of_nonneg_right r (a true).le using 1
      field_simp
  · simp only [if_neg k,mul_one]
    constructor
    · convert! mul_le_mul_of_nonneg_right l (a (x j)).le using 1
      ring
    · convert! mul_le_mul_of_nonneg_right r (a (x j)).le using 1
      ring

theorem multFit (l : FitP S F J d p q) (j : SiteX n) {v : Bool → ℝ} (a : ∀ b, 0 < v b) :
    FitP S F J d (multP p j v) (multP q j v) := by
  refine ⟨multLive l.lp j a,multLive l.lq j a,?_,?_⟩
  · intro i h
    obtain ⟨b,t⟩ := l.fixed i h
    refine ⟨b,fun x y => ?_⟩
    simp [multP,(t x y).1,(t x y).2]
  · intro i u w
    obtain ⟨H,s,r,t⟩ := l.interior i u w
    exact ⟨_,mul_pos s (by split;exact div_pos (a _) (a _);exact one_pos),
      multOdds r a j,multOdds t a j⟩

theorem reFit (l : FitP S F J d p q) {s : SiteX n → Bool → ℝ} (h : ∀ j b, 0 < s j b)
    (E : Finset (SiteX n)) : FitP S F J d (reP p s E) (reP q s E) := by
  induction E using Finset.induction_on with
  | empty => unfold reP; simpa using l
  | @insert j E e ih =>
    have a := multFit ih j (h j)
    unfold multP reP at a
    unfold reP
    simpa only [prod_insert e,mul_assoc, mul_comm, mul_left_comm] using a

theorem lockOdds {H : ℝ} (h : oddsP p i J d H) (e : j ≠ i) (b : Bool) :
    oddsP (lockP p j b) i J d H := by
  intro x u
  simp only [lockP,changeVal,if_neg e]
  split
  · exact h _ u
  · simp

theorem lockLive (l : LiveP p) {H : ℝ} (r : 0 < H) (h : oddsP p i J d H)
    (k : ∀ j b, 0 < J i j b) (b : Bool) :
    LiveP (lockP p i b) := by
  obtain ⟨x,z⟩ := liveConfig l
  have m : ∀ a, 0 ≤ lockP p i b a := fun a => by
    unfold lockP; split; exact l.nn _; exact le_rfl
  by_cases e : x i = b
  · exact liveOf m (a:=x) (by simpa [lockP,e])
  have v : changeP i x i = b := by rw [changeVal,if_pos rfl]; cases s : x i <;> cases b <;> simp_all
  refine liveOf m (a:=changeP i x) ?_
  rw [lockP,if_pos v]
  cases b
  · have u := (h (changeP i x) v).2
    have f : changeP i (changeP i x) = x := (changeP i).left_inv _
    rw [f] at u
    refine lt_of_not_ge ?_
    intro y
    have t := le_antisymm y (l.nn _)
    rw [t,zero_mul,zero_mul] at u
    exact z.not_ge u
  · have t : x i = false := Bool.not_eq_true _ |>.mp e
    exact lt_of_lt_of_le (mul_pos (mul_pos z (prod_pos fun j _ => k j _))
      (mul_pos r (Real.exp_pos _))) (h x t).1

theorem lockFit (l : FitP S F J d p q) (y : i ∈ S) (w : F i < 2)
    (k : ∀ j b, 0 < J i j b) (b : Bool) :
    FitP (S.erase i) F J d (lockP p i b) (lockP q i b) := by
  obtain ⟨_,u,z,t⟩ := l.interior i y w
  refine ⟨lockLive l.lp u z k b,lockLive l.lq u t k b,?_,?_⟩
  · intro j h
    by_cases e : j = i
    · subst j
      exact ⟨b,fun x a => by simp [lockP,a]⟩
    · obtain ⟨c,r⟩ := l.fixed j (fun v => h (mem_erase.mpr ⟨e,v⟩))
      exact ⟨c,fun x a => by simp [lockP,(r x a).1,(r x a).2]⟩
  · intro j h m
    obtain ⟨e,v⟩ := mem_erase.mp h
    obtain ⟨H,r,f,g⟩ := l.interior j v m
    exact ⟨H,r,lockOdds f (Ne.symm e) b,lockOdds g (Ne.symm e) b⟩

end Marked
end
end

/-! Telescope -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ} {p q : Spins n → ℝ}
variable {S : Finset (SiteX n)} {i j : SiteX n} {F : SiteX n → ℝ}
  {J : SiteX n → SiteX n → Bool → ℝ} {d : ℝ}

theorem fixedProb (l : FitP S F J d p q) (u : i ∉ S) :
    probP p i = probP q i := by
  obtain ⟨b,e⟩ := l.fixed i u
  have w (f : Spins n → ℝ) (h : LiveP f) (k : ∀ a, a i ≠ b → f a = 0) :
      probP f i = if b then 1 else 0 := by
    have z : lockP f i true = fun a => if b then f a else 0 := by
      funext a
      unfold lockP
      by_cases y : a i = b
      · rw [y]
      · simp [k a y]
    rw [probP,z]
    split
    · exact div_self h.pos.ne'
    · simp [massP]
  rw [w p l.lp (fun _ a => (e _ a).1),w q l.lq (fun _ a => (e _ a).2)]

def diffP (F : SiteX n → ℝ) (J : SiteX n → SiteX n → Bool → ℝ) (d : ℝ)
    (S : Finset (SiteX n)) (B : SiteX n → ℝ) :=
  ∀ {p q : Spins n → ℝ}, FitP S F J d p q → ∀ i, |probP p i - probP q i| ≤ B i

theorem tiltGap {B C : SiteX n → ℝ} (l : FitP S F J d p q) (r : diffP F J d S B)
    {v : SiteX n → Bool → ℝ} (k : ∀ j b, 0 < v j b)
    (hn : ∀ j, 0 ≤ C j) (h : ∀ j, spanP (v j true) (v j false) (C j)) (E : Finset (SiteX n)) :
    spanP (massP (reP p v E)/massP p) (massP (reP q v E)/massP q) (∑ j ∈ E, C j * B j) := by
  induction E using Finset.induction_on with
  | empty =>
    have y (f : Spins n → ℝ) : reP f v ∅ = f := by funext x; simp [reP]
    rw [y,y,div_self l.lp.pos.ne',div_self l.lq.pos.ne',sum_empty]
    exact spanRefl _
  | @insert j E e ih =>
    have a := reFit l k E
    have b := jumpP a.lp a.lq j (k j) (hn j) (h j) (fun w m => r (multFit a j m) j)
    have t := spanMul b ih (div_pos a.lp.pos l.lp.pos) (div_pos (multLive a.lq j (k j)).pos a.lq.pos)
    have y (f : Spins n → ℝ) : reP f v (insert j E) = multP (reP f v E) j (v j) := by
      funext x
      simp [reP,multP,prod_insert e,mul_comm,mul_left_comm]
    rw [sum_insert e]
    rwa [div_mul_div_cancel₀ a.lp.pos.ne',div_mul_div_cancel₀ a.lq.pos.ne',
      ← y,← y] at t

theorem sumOdds {H : ℝ} (h : oddsP p i J d H) :
    let z := massP (reP (lockP p i false) (J i) univ)
    z*(H*Real.exp (-d)) ≤ massP (lockP p i true) ∧
      massP (lockP p i true) ≤ z*(H*Real.exp d) := by
  have w (x : Spins n) :
      let u := reP (lockP p i false) (J i) univ x
      u*(H*Real.exp (-d)) ≤ lockP p i true (changeP i x) ∧
      lockP p i true (changeP i x) ≤ u*(H*Real.exp d) := by
    cases e : x i
    · simpa [lockP,reP,changeVal,e] using h x e
    · simp [lockP,reP,changeVal,e]
  dsimp [massP]
  rw [← Equiv.sum_comp (changeP i) (lockP p i true),sum_mul,sum_mul]
  exact ⟨sum_le_sum fun x _ => (w x).1,sum_le_sum fun x _ => (w x).2⟩

theorem oddsRecovery (_l : LiveP p) (i : SiteX n) (v : LiveP (lockP p i false)) :
    probP p i = splitP (massP (lockP p i true)/massP (lockP p i false)) 1 := by
  have e := v.pos
  rw [probP,splitP,← massPlus p i]
  field_simp

theorem singleStep {B C : SiteX n → ℝ} (l : FitP S F J d p q)
    (u : i ∈ S) (f : F i < 2) (r : diffP F J d (S.erase i) B)
    (k : ∀ j b, 0 < J i j b)
    (hn : ∀ j, 0 ≤ C j) (h : ∀ j, spanP (J i j true) (J i j false) (C j)) :
    |probP p i - probP q i| ≤ d/2 + ∑ j, C j * B j := by
  obtain ⟨H,s,o,t⟩ := l.interior i u f
  have a := lockFit l u f k false
  have b := lockFit l u f k true
  have c := reFit a k univ
  have v := tiltGap a r k hn h univ
  have z := sumOdds o
  have y := sumOdds t
  have j := spanBox (div_pos b.lp.pos c.lp.pos) (div_pos b.lq.pos c.lq.pos) s
    ((le_div_iff₀' c.lp.pos).mpr z.1) ((div_le_iff₀' c.lp.pos).mpr z.2)
    ((le_div_iff₀' c.lq.pos).mpr y.1) ((div_le_iff₀' c.lq.pos).mpr y.2)
  have m := spanMul j v (div_pos c.lp.pos a.lp.pos) (div_pos b.lq.pos c.lq.pos)
  rw [div_mul_div_cancel₀ c.lp.pos.ne',div_mul_div_cancel₀ c.lq.pos.ne'] at m
  rw [oddsRecovery l.lp i a.lp,oddsRecovery l.lq i a.lq]
  exact m 1 one_pos

end Marked
end
end

#print Marked.LiveP
#print Marked.FitP
#check Marked.massPlus
#print axioms Marked.massPlus
#check Marked.lockNN
#print axioms Marked.lockNN
#check Marked.liveConfig
#print axioms Marked.liveConfig
#check Marked.liveOf
#print axioms Marked.liveOf
#check Marked.multLive
#print axioms Marked.multLive
#check Marked.multMass
#print axioms Marked.multMass
#check Marked.multProb
#print axioms Marked.multProb
#check Marked.probRange
#print axioms Marked.probRange
#check Marked.responseP
#print axioms Marked.responseP
#check Marked.jumpP
#print axioms Marked.jumpP
#check Marked.changeVal
#print axioms Marked.changeVal
#check Marked.multOdds
#print axioms Marked.multOdds
#check Marked.multFit
#print axioms Marked.multFit
#check Marked.reFit
#print axioms Marked.reFit
#check Marked.lockOdds
#print axioms Marked.lockOdds
#check Marked.lockLive
#print axioms Marked.lockLive
#check Marked.lockFit
#print axioms Marked.lockFit
#check Marked.fixedProb
#print axioms Marked.fixedProb
#check Marked.tiltGap
#print axioms Marked.tiltGap
#check Marked.sumOdds
#print axioms Marked.sumOdds
#check Marked.oddsRecovery
#print axioms Marked.oddsRecovery
#check Marked.singleStep
#print axioms Marked.singleStep
