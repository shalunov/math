module

public import DiscrepancyCore
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Signed kernels and exact denominator tuning

We keep a zero-one system with a one-dimensional integral kernel. Its
negative mass will become the required denominator. Subset sums of the
signed vector are recorded so that we can add new binary equations
without assigning persistent names to the coordinates.
-/

namespace BinaryDiscrepancy.Walsh

variable {I J K L : Type} [Fintype J] [Fintype L]
variable {B : I → J → ℕ} {w x : J → ℤ}

def generates (B : I → J → ℕ) (w : J → ℤ) : Prop :=
  (∀ i, irow B w i=0) ∧ ∀ q, (∀ i, irow B q i=0) → ∃ c : ℤ, q=times c w

def negMass (w : J → ℤ) := ∑ j, (-w j).toNat

def absVec (w : J → ℤ) (j : J) := (w j).natAbs

def turn (w : J → ℤ) (q : J → ℕ) (j : J) : ℤ :=
  if w j<0 then -(q j : ℤ) else q j

def unflip (B : I → J → ℕ) (w : J → ℤ) : Option I → J → ℕ
  | none, j => if w j<0 then 1 else 0
  | some i, j => if w j<0 then 1-B i j else B i j

omit [Fintype J] in
lemma binary_unflip (hb : Binary B) (w : J → ℤ) : Binary (unflip B w) := by
  intro i j
  cases i <;> simp only [unflip] <;> split <;> simp [hb _ _]

lemma negMass_row (B : I → J → ℕ) (w : J → ℤ) :
    row (unflip B w) (absVec w) none = negMass w := by
  unfold row negMass
  apply Finset.sum_congr rfl
  intro j _
  simp only [unflip,absVec]
  split <;> simp <;> omega

omit [Fintype J] in
lemma turn_abs (w : J → ℤ) : turn w (absVec w)=w := by
  funext j
  simp only [turn,absVec]
  split <;> omega

lemma turned_row (hb : Binary B) (w : J → ℤ) (q : J → ℕ) (i : I) :
    (row (unflip B w) q (some i) : ℤ) =
      row (unflip B w) q none + irow B (turn w q) i := by
  unfold row irow
  rw [Nat.cast_sum,Nat.cast_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases (show B i j = 0 ∨ B i j = 1 by have := hb i j;omega) with h | h <;>
    by_cases e : w j<0 <;> simp [unflip,turn,e,h]

lemma signed_ray (hb : Binary B) (hg : generates B w) (hd : 0<negMass w) :
    Ray (unflip B w) (absVec w) (negMass w) := by
  have hu : Uniform (unflip B w) (absVec w) (negMass w) := by
    rintro (_|i)
    · exact negMass_row B w
    have h := turned_row hb w (absVec w) i
    rw [turn_abs,hg.1,negMass_row,add_zero] at h
    exact_mod_cast h
  refine ⟨hd,hu,?_⟩
  intro q e _ hq
  obtain ⟨c,hc⟩ := hg.2 (turn w q) (by
    intro i
    have h := turned_row hb w q i
    rw [hq,hq] at h
    omega)
  have hq' : liftN q = times c (liftN (absVec w)) := by
    funext j
    have h := congrFun hc j
    have h' := congrFun (turn_abs w) j
    simp only [turn,times] at h h'
    simp only [liftN,times]
    by_cases h₀ : w j < 0
    · rw [ite_eq_left h₀] at h h'
      rw [← h',mul_neg] at h
      omega
    · rw [ite_eq_right h₀] at h h'
      exact h.trans (by rw [h'])
  have he : (e : ℤ) = c * negMass w := by
    have h := congrArg (fun z => irow (unflip B w) z none) hq'
    simp only [irow_times,irow_lift,hq none,hu none] at h
    exact h
  have hc' : 0≤c := by
    by_contra! hc'
    have hn := mul_neg_of_neg_of_pos hc' (show 0<(negMass w:ℤ) by omega)
    omega
  refine ⟨c.toNat,?_,?_⟩
  · have h := congrArg Int.toNat he
    simpa [Int.toNat_mul hc' (by omega : 0≤(negMass w:ℤ))] using h
  funext j
  have h := congrArg Int.toNat (congrFun hq' j)
  simpa [liftN,times,scaled, Int.toNat_mul hc' (by omega : 0≤(absVec w j:ℤ))] using h

def dot (p : J → ℕ) (w : J → ℤ) := ∑ j, (p j : ℤ)*w j

def pick (w : J → ℤ) (v : ℤ) := ∃ p, (∀ j, p j≤1) ∧ dot p w=v

def Reach (s d : ℕ) (S : Set ℤ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (B : I → J → ℕ) (w : J → ℤ),
    Fintype.card I+1 ≤ s ∧ Binary B ∧ generates B w ∧ negMass w=d ∧
    ∀ z∈S, pick w z

variable {s d n : ℕ} {S T : Set ℤ} {z : ℤ}

theorem Reach.denominator (h : Reach s d S) (hd : 0<d) : t d ≤ s := by
  obtain ⟨I,J,ι,κ,B,w,hs,hb,hg,rfl,_⟩ := h
  rw [t_iff hd (by omega)]
  exact admit_ray (by simpa) (binary_unflip hb w) (signed_ray hb hg hd)

lemma Reach.weaken (h : Reach s d S) (hs : s ≤ n) (ht : T ⊆ S) : Reach n d T := by
  obtain ⟨I,J,ι,κ,B,w,h₁,hb,hg,hd,hp⟩ := h
  exact ⟨I,J,ι,κ,B,w,h₁.trans hs,hb,hg,hd,fun z hz => hp z (ht hz)⟩

def plus (S : Set ℤ) (z : ℤ) : Set ℤ := {x | x∈S ∨ ∃ y∈S, x=y+z}

lemma plus₀ (S : Set ℤ) (z : ℤ) : S ⊆ plus S z := fun _ h => Or.inl h
lemma plus₁ (h : z∈S) (a : ℤ) : z+a∈plus S a := Or.inr ⟨z,h,rfl⟩
lemma plus₂ (h : (0:ℤ)∈S) (a : ℤ) : a∈plus S a := by simpa using plus₁ h a

lemma dot_times (p : J → ℕ) (w : J → ℤ) (a : ℤ) :
    dot p (times a w) = a*dot p w := by
  unfold dot times
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => mul_left_comm _ _ _)

lemma dot_option (p : J → ℕ) (a : ℕ) (q : Option J → ℤ) :
    dot (extend p a) q = a*q none + dot p (q ∘ some) := by
  simp only [dot,Fintype.sum_option,extend,Function.comp_apply]

def prepend (a : ℤ) (w : J → ℤ) : Option J → ℤ
  | none => a
  | some j => w j

lemma Reach.adjoin (h : Reach s d S) (hz : z∈S) :
    Reach (s+1) (d+z.toNat) (plus S (-z)) := by
  obtain ⟨I,J,ι,κ,B,w,h₁,hb,hg,rfl,hp⟩ := h
  obtain ⟨p,hp₁,hp₂⟩ := hp z hz
  refine ⟨Option I,Option J,inferInstance,inferInstance,
    BinaryDiscrepancy.adjoin B p,prepend (-z) w,by simpa using h₁,
    binary_adjoin hb hp₁,⟨?_,?_⟩,?_,?_⟩
  · rintro (_|i)
    · change dot (extend p 1) (prepend (-z) w)=0
      rw [dot_option]
      change (1:ℕ) * (-z:ℤ) + dot p w=0
      simp [hp₂]
    change dot (extend (B i) 0) (prepend (-z) w)=0
    rw [dot_option]
    change (0:ℕ) * (-z:ℤ) + irow B w i = 0
    simp [hg.1 i]
  · intro q hq
    obtain ⟨c,hc⟩ := hg.2 (q ∘ some) (by
      intro i
      have h := hq (some i)
      change dot (extend (B i) 0) q=0 at h
      rw [dot_option] at h
      rw [Nat.cast_zero,zero_mul,zero_add] at h
      exact h)
    refine ⟨c,?_⟩
    funext j
    cases j with
    | some j => exact congrFun hc j
    | none =>
      have h := hq none
      change dot (extend p 1) q=0 at h
      rw [dot_option,Nat.cast_one,one_mul,hc,dot_times,hp₂] at h
      change q none = c*(-z)
      rw [mul_neg];omega
  · simp only [negMass,Fintype.sum_option,prepend,neg_neg,add_comm]
  rintro a (ha|⟨b,hb',rfl⟩)
  · obtain ⟨p',h₁',h₂'⟩ := hp a ha
    refine ⟨extend p' 0,by rintro (_|j) <;> simp [extend,h₁'],?_⟩
    rw [dot_option,Nat.cast_zero,zero_mul,zero_add]
    exact h₂'
  obtain ⟨p',h₁',h₂'⟩ := hp b hb'
  refine ⟨extend p' 1,by rintro (_|j) <;> simp [extend,h₁'],?_⟩
  rw [dot_option,Nat.cast_one,one_mul,add_comm]
  exact congrArg (· + (-z)) h₂'

lemma Reach.debit (h : Reach s d S) (hn : (n:ℤ)∈S) :
    Reach (s+1) (d+n) (plus S (-(n:ℤ))) := by simpa using h.adjoin hn

lemma Reach.credit (h : Reach s d S) (hn : -(n:ℤ)∈S) :
    Reach (s+1) d (plus S n) := by simpa using h.adjoin hn

lemma initial : Reach 2 1 (plus {0} 1) := by
  let w : Bool → ℤ := fun b => if b then 1 else -1
  let B : Unit → Bool → ℕ := fun _ _ => 1
  refine ⟨Unit,Bool,inferInstance,inferInstance,B,w,by simp,
    fun _ _ => le_rfl,⟨fun i => by simp [irow,B,w],?_⟩,
    by simp [negMass,w],?_⟩
  · intro q h
    have hq := h ()
    simp [irow,B] at hq
    refine ⟨q true,?_⟩
    funext i
    cases i <;> simp [times,w]; omega
  rintro a (ha|⟨v,hv,rfl⟩)
  · have ha' : a=0 := ha
    exact ⟨0,fun _ => by simp,by simp [dot,ha']⟩
  have hv' : v=0 := hv
  refine ⟨fun b => if b then 1 else 0,by intro b;cases b <;> decide,?_⟩
  simp [dot,w,hv']

/-- Add any prescribed multiple of a positive subset sum, using at most
three rows for each bit of the multiplier. -/
lemma Reach.multiple (h : Reach s d S) (h₀ : (0:ℤ) ∈ S) {W : ℕ} (hw : (W:ℤ) ∈ S)
    (k : ℕ) (a : ℕ) (ha : a < 2^k) : ∃ T, Reach (s+3*k) (d+a*W) T := by
  induction k generalizing s d S W a with
  | zero =>
    simp only [pow_zero] at ha
    have : a=0 := by omega
    exact ⟨S,by simpa [this]⟩
  | succ k ih =>
    by_cases hz : a=0
    · simpa [hz] using (show ∃ T, Reach (s+3*(k+1)) d T from
        ⟨S,h.weaken (by omega) (Set.Subset.refl _)⟩)
    let p := plus S (-(W:ℤ))
    let q := plus p W
    have hu : Reach (s+1+1) (d+W) q := (h.debit hw).credit (plus₂ h₀ _)
    have hpw : (W:ℤ) ∈ p := plus₀ _ _ hw
    have hqw : ((2*W:ℕ):ℤ) ∈ q := by
      have e := plus₁ hpw W
      rw [show (W:ℤ)+W=((2*W:ℕ):ℤ) by omega] at e
      exact e
    have hq₀ : (0:ℤ)∈q := plus₀ _ _ (plus₀ _ _ h₀)
    let b := (a-1)/2
    rw [pow_succ] at ha
    have hb : b<2^k := by dsimp [b];omega
    have he : a=1+2*b ∨ a=2+2*b := by dsimp [b];omega
    rcases he with he|he
    · obtain ⟨T,hT⟩ := ih hu hq₀ hqw b hb
      rw [he,show d+(1+2*b)*W=d+W+b*(2*W) by ring]
      exact ⟨T,hT.weaken (by omega) (Set.Subset.refl _)⟩
    have hu' := hu.debit (plus₀ _ _ hpw)
    obtain ⟨T,hT⟩ := ih hu' (plus₀ _ _ hq₀) (plus₀ _ _ hqw) b hb
    rw [he,show d+(2+2*b)*W=d+W+W+b*(2*W) by ring]
    exact ⟨T,hT.weaken (by omega) (Set.Subset.refl _)⟩

/-- A k-place base-two number whose coefficients are nonnegative
members of S, not necessarily zero or one. -/
inductive Horner (S : Set ℤ) : ℕ → ℕ → Prop
  | zero : Horner S 0 0
  | step {k m a : ℕ} : Horner S k m → (a:ℤ)∈S → Horner S (k+1) (2*m+a)

variable {k W : ℕ}

lemma Horner.mono (h : Horner S k n) (ht : S ⊆ T) : Horner T k n := by
  induction h with
  | zero => exact .zero
  | step _ ha ih => exact .step ih (ht ha)

lemma Horner.add (h : Horner S k n) (W b : ℕ) (hb : b<2^k) :
    Horner (plus S W) k (n+b*W) := by
  induction h generalizing b with
  | zero =>
    have he : b=0 := by simp only [pow_zero] at hb;omega
    rw [he,zero_mul,add_zero]
    exact .zero
  | @step k m a _ ha ih =>
    rw [pow_succ] at hb
    have h' := ih (b/2) (by omega)
    rcases (show b=2*(b/2) ∨ b=2*(b/2)+1 by omega) with e | e
    · rw [show 2*m+a+b*W=2*(m+(b/2)*W)+a by
        calc
          _ = 2*m + a + (2*(b/2))*W := by rw [← e]
          _ = _ := by ring]
      exact .step h' (plus₀ _ _ ha)
    rw [show 2*m+a+b*W=2*(m+(b/2)*W)+(a+W) by
      calc
        _ = 2*m+a+(2*(b/2)+1)*W := by rw [← e]
        _ = _ := by ring]
    exact .step h' (by simpa using plus₁ ha W)

def Full (S : Set ℤ) (k W : ℕ) : Prop := ∀ n<W, Horner S k n

lemma Full.next (h : Full S k W) (hw : 0<W) :
    Full (plus S W) k (2^k*W) := by
  intro n hn
  have hb : n/W<2^k := (Nat.div_lt_iff_lt_mul hw).mpr hn
  have he := (h _ (Nat.mod_lt n hw)).add W _ hb
  rwa [Nat.mul_comm (n/W) W,Nat.mod_add_div] at he

lemma Full.one (k : ℕ) : Full {0} k 1 := by
  suffices h : Horner {0} k 0 by
    intro n hn
    rwa [show n=0 by omega]
  induction k with
  | zero => exact .zero
  | succ k ih => exact .step (a:=0) ih (by simp)

/-- One complement per step makes the cost in negative mass independent
of all the chosen bit planes. -/
lemma Horner.tune (h : Horner S k n) (hw : n<W)
    (hS : Reach s d T) (hsub : S ⊆ T) (h₀ : (0:ℤ)∈T) (hW : (W:ℤ)∈T) :
    ∃ U, Reach (s+4*k) (d+k*W) U ∧ T ⊆ U ∧ -(n:ℤ) ∈ U := by
  induction h with
  | zero => exact ⟨T,by simpa, Set.Subset.refl _,by simpa⟩
  | @step k m a _ ha ih =>
    obtain ⟨U,hu,htu,hum⟩ := ih (by omega)
    have h₁ := hu.credit hum
    have h₂ := h₁.credit (plus₀ _ _ hum)
    have h₃ := h₂.debit (n:=2*m+a) (by
      have he := plus₁ (plus₁ (htu (hsub ha)) m) m
      rwa [show (a:ℤ)+m+m=((2*m+a:ℕ):ℤ) by omega] at he)
    have h₄ := h₃.debit (n:=W-(2*m+a)) (by
      have he := plus₁ (plus₀ _ (m:ℤ) (plus₀ _ (m:ℤ) (htu hW))) (-((2*m+a:ℕ):ℤ))
      rwa [show (W:ℤ)+-((2*m+a:ℕ):ℤ)=((W-(2*m+a):ℕ):ℤ) by omega] at he)
    rw [show s+4*k+1+1+1+1=s+4*(k+1) by omega,
      show d+k*W+(2*m+a)+(W-(2*m+a))=d+(k+1)*W by rw [Nat.succ_mul k W];omega] at h₄
    refine ⟨_,h₄,?_,?_⟩
    · exact fun _ h => plus₀ _ _ (plus₀ _ _ (plus₀ _ _ (plus₀ _ _ (htu h))))
    exact plus₀ _ _ (plus₂ (plus₀ _ _ (plus₀ _ _ (htu h₀))) _)

def Ready (s d k W : ℕ) : Prop :=
  ∃ S, (0:ℤ)∈S ∧ Full S k W ∧ Reach s d (plus S W)

theorem Ready.finish (h : Ready s d k W) (hw : 0<W) {a l : ℕ}
    (ha : 0<a) (hl : d + k*W ≤ a) (hu : a < 2^l*W) :
    t a ≤ s+4*k+2+3*l := by
  obtain ⟨S,h₀,hfull,hs⟩ := h
  let b := a-(d+k*W)
  let r := b%W
  let q := b/W
  have hr : r<W := Nat.mod_lt _ hw
  have hq : q<2^l := (Nat.div_lt_iff_lt_mul hw).mpr (by dsimp [b]; omega)
  obtain ⟨T,ht,hst,htr⟩ := (hfull r hr).tune hr hs (plus₀ _ _) (plus₀ _ _ h₀) (plus₂ h₀ _)
  have h₁ := ht.credit htr
  have h₂ := h₁.debit (n:=r) (plus₂ (hst (plus₀ _ _ h₀)) _)
  obtain ⟨U,hU⟩ := h₂.multiple (plus₀ _ _ (plus₀ _ _ (hst (plus₀ _ _ h₀))))
    (plus₀ _ _ (plus₀ _ _ (hst (plus₂ h₀ _)))) l q hq
  have hb : r+q*W=b := by dsimp [r,q];rw [Nat.mul_comm (b/W),Nat.mod_add_div]
  rw [show d+k*W+r+q*W=a by dsimp [b] at hb;omega] at hU
  exact hU.denominator ha

section Appending

variable {D : K → L → ℕ} {g : L → ℤ} [Fintype K]

def sep {α β M : Type} (f : α → M) (g : β → M) : α ⊕ β → M := Sum.elim f g

lemma dot_sep (p : J → ℕ) (r : L → ℕ) (q : J ⊕ L → ℤ) :
    dot (sep p r) q = dot p (q ∘ Sum.inl) + dot r (q ∘ Sum.inr) := by
  simp only [dot,sep,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Function.comp_apply]

lemma pick_sep {a b : ℤ} (hp : pick w a) (hr : pick g b) :
    pick (sep w g) (a+b) := by
  obtain ⟨p,hp,hp'⟩ := hp
  obtain ⟨r,hr,hr'⟩ := hr
  refine ⟨sep p r,?_,?_⟩
  · rintro (j|l)
    · exact hp j
    exact hr l
  rw [dot_sep]
  exact congrArg₂ (· + ·) hp' hr'

def atom [DecidableEq L] (j : L) (l : L) : ℕ := if l=j then 1 else 0

omit [Fintype L] in
lemma atom_le [DecidableEq L] (j l : L) : atom j l ≤ 1 := by
  unfold atom;split <;> decide

lemma dot_atom [DecidableEq L] (j : L) (q : L → ℤ) : dot (atom j) q=q j := by
  simp [dot,atom,ite_mul]

lemma dot_zero (q : L → ℤ) : dot 0 q=0 := by simp [dot]

def glue [DecidableEq L] (B : I → J → ℕ) (D : K → L → ℕ) (p : J → ℕ) (j : L) :
    I ⊕ Option K → J ⊕ L → ℕ
  | .inl i => sep (B i) 0
  | .inr none => sep p (atom j)
  | .inr (some k) => sep 0 (D k)

omit [Fintype J] [Fintype K] [Fintype L] in
lemma binary_glue [DecidableEq L] (hb : Binary B) (hd : Binary D)
    {p : J → ℕ} (hp : ∀ j,p j ≤ 1) (j : L) : Binary (glue B D p j) := by
  rintro (i|(_|k)) (l|l) <;> simp [glue,sep,hb _ _,hd _ _,hp,atom_le]

omit [Fintype K] in
lemma glue_eq [DecidableEq L] (B : I → J → ℕ) (D : K → L → ℕ) (p : J → ℕ) (j : L)
    (q : J ⊕ L → ℤ) : (∀ i, irow (glue B D p j) q i=0) ↔
      (∀ i, irow B (q ∘ Sum.inl) i=0) ∧ dot p (q ∘ Sum.inl)+q (.inr j)=0 ∧
        (∀ k, irow D (q ∘ Sum.inr) k=0) := by
  change (∀ i, dot (glue B D p j i) q=0) ↔ _
  simp only [Sum.forall,Option.forall,glue,dot_sep,dot_zero,dot_atom,zero_add,add_zero,
    Function.comp_apply]
  rfl

def Based (D : K → L → ℕ) (g : L → ℤ) (j : L) : Prop :=
  (∀ k, irow D g k=0) ∧ ∀ (c : ℤ) q, q j=c*g j → (∀ k, irow D q k=0) → q=times c g

lemma Reach.append_block (h : Reach s d S) (h₀ : (0:ℤ)∈S) (hw : (W:ℤ)∈S)
    (hd : Binary D) {j : L} (hg : Based D g j) (hj : g j = W)
    (ht : ∀ z∈T, ∃ a∈S, ∃ b, pick g b ∧ z=a+b) :
    Reach (s+Fintype.card K+2) (d+W+negMass g) T := by
  classical
  obtain ⟨I,J,ι,κ,B,w,h₁,hb,hb',hm,hp⟩ := h.debit hw
  obtain ⟨p,hp₁,hp₂⟩ := hp _ (plus₂ h₀ (-(W:ℤ)))
  refine ⟨I ⊕ Option K,J ⊕ L,inferInstance,inferInstance,glue B D p j,sep w g,
    by simp only [Fintype.card_sum,Fintype.card_option];omega,
    binary_glue hb hd hp₁ _,⟨?_,?_⟩,?_,?_⟩
  · exact (glue_eq _ _ _ _ _).mpr ⟨hb'.1,show dot p w+g j=0 by rw [hp₂,hj,neg_add_cancel],hg.1⟩
  · intro q hq
    obtain ⟨hl,he,hr⟩ := (glue_eq _ _ _ _ _).mp hq
    obtain ⟨c,hc⟩ := hb'.2 _ hl
    rw [hc,dot_times,hp₂,mul_neg] at he
    have hc' := hg.2 c (q ∘ Sum.inr) (by simp only [Function.comp_apply,hj];omega) hr
    refine ⟨c,?_⟩
    funext l
    cases l with
    | inl l => exact congrFun hc l
    | inr l => exact congrFun hc' l
  · rw [← hm];simp [negMass,sep,Fintype.sum_sum_type]
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := ht z hz
  exact pick_sep (hp _ (plus₀ _ _ ha)) hb

end Appending

section Hadamard

/-- Normalized Sylvester matrices. The chosen constant row will be
omitted when passing to incidence matrices. -/
def Hadamard (n : ℕ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I)
    (e : I) (H : I → J → ℤ),
    Fintype.card I=n ∧ Fintype.card J=n ∧ (∀ j,H e j=1) ∧
    (∀ i j, H i j=1 ∨ H i j = -1) ∧
      ∀ i l, (∑ j,H i j*H l j)=if i=l then (n:ℤ) else 0

lemma sylvester (k : ℕ) : Hadamard (2^k) := by
  induction k with
  | zero =>
    refine ⟨Unit,Unit,inferInstance,inferInstance,inferInstance,(),fun _ _ => 1,?_⟩
    simp
  | succ k ih =>
    obtain ⟨I,J,ι,κ,δ,e,H,hi,hj,he,hv,ho⟩ := ih
    let M : I ⊕ I → J ⊕ J → ℤ :=
      sep (fun i => sep (H i) (H i)) (fun i => sep (H i) (fun j => -H i j))
    refine ⟨I ⊕ I,J ⊕ J,inferInstance,inferInstance,inferInstance,.inl e,M,
      by simp [hi,pow_succ,Nat.mul_two],by simp [hj,pow_succ,Nat.mul_two],?_,?_,?_⟩
    · rintro (j|j) <;> exact he j
    · rintro (i|i) (j|j) <;> try exact hv i j
      change -H i j=1 ∨ -H i j = -1
      have := hv i j;omega
    rintro (i|i) (l|l) <;> simp [M,sep,Fintype.sum_sum_type,Finset.sum_neg_distrib,ho,pow_succ] <;>
      split <;> ring

variable {a R : ℕ}

/-- The zero-one block of a normalized Hadamard matrix. Its row sum is
twice R and its Gram matrix is R times the sum of identity and all-ones. -/
def Design (R : ℕ) (D : Fin a → J → ℕ) : Prop :=
  Binary D ∧ (∀ i,(∑ j,(D i j:ℤ))=2*R) ∧
    ∀ i l,dot (D i) (liftN (D l))=R+(if i=l then (R:ℤ) else 0)

lemma design_of_signs {H : Fin a → J → ℤ} (hj : Fintype.card J=4*R)
    (hv : ∀ i j,H i j=1 ∨ H i j= -1) (hz : ∀ i,(∑ j,H i j)=0)
    (ho : ∀ i l,(∑ j,H i j*H l j)=if i=l then (4:ℤ)*R else 0) :
    ∃ D : Fin a → J → ℕ, Design R D := by
  let D := fun i j => if H i j=1 then (0:ℕ) else 1
  have e (i j) : 2*(D i j:ℤ) = 1-H i j := by
    rcases hv i j with he|he <;> simp [D,he]
  refine ⟨D,?_,?_,?_⟩
  · intro i j;unfold D;split <;> decide
  · intro i
    have h : 2*(∑ j,(D i j:ℤ))=4*R := by
      simp only [Finset.mul_sum,e,Finset.sum_sub_distrib,hz]
      simp [hj]
    omega
  intro i l
  have h : 4*dot (D i) (liftN (D l))=(∑ _ : J,(1:ℤ))-(∑ j,H i j)-(∑ j,H l j)+
      ∑ j,H i j*H l j := by
    unfold dot liftN
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = (2*(D i j:ℤ))*(2*(D l j:ℤ)) := by ring
      _ = _ := by rw [e,e];ring
  rw [hz,hz,ho] at h
  simp [hj] at h
  split at * <;> omega

lemma design_exists (k : ℕ) {a : ℕ} (ha : a+1=4*2^k) :
    ∃ (J : Type) (_ : Fintype J) (D : Fin a → J → ℕ),
      Fintype.card J=4*2^k ∧ Design (2^k) D := by
  classical
  obtain ⟨I,J,ι,κ,δ,e,H,hi,hj,he,hv,ho⟩ := sylvester (k+2)
  have heq : 2^(k+2)=4*2^k := by rw [pow_add];ring
  rw [heq] at hi hj
  have hs : Fintype.card {x : I // ¬ x=e}=a := by
    rw [Fintype.card_subtype_compl (fun x => x=e)]
    simp [hi,← ha]
  let f := (Fintype.equivFinOfCardEq hs).symm
  let M := fun i j => H (f i).val j
  have hz : ∀ i,(∑ j,M i j)=0 := by
    intro i
    have h := ho (f i).val e
    simp only [ite_eq_right (f i).property,he,mul_one] at h
    exact h
  have hm : ∀ i l,(∑ j,M i j*M l j)=if i=l then (4:ℤ)*(2^k:ℕ) else 0 := by
    intro i l
    have h := ho (f i).val (f l).val
    simp only [show (f i).val=(f l).val ↔ i=l from Subtype.val_injective.eq_iff.trans
      f.injective.eq_iff,heq] at h
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using h
  obtain ⟨D,hD⟩ := design_of_signs hj (fun i j => hv (f i).val j) hz hm
  exact ⟨J,κ,D,hj,hD⟩

end Hadamard

section Block

variable {a R : ℕ} {D : Fin a → J → ℕ}

abbrev Var (a : ℕ) (J : Type) := Fin (a+1) ⊕ J ⊕ Fin 3
abbrev Eqn (a : ℕ) (J : Type) := J ⊕ Fin a ⊕ Fin 3

def three {M : Type} (x y z : M) (i : Fin 3) := if i=0 then x else if i=1 then y else z

lemma three_zero {M : Type} (x y z : M) : three x y z 0=x := rfl
lemma three_one {M : Type} (x y z : M) : three x y z 1=y := rfl
lemma three_two {M : Type} (x y z : M) : three x y z 2=z := rfl

lemma all_three (p : Fin 3 → Prop) :
    (∀ i,p i) ↔ p 0 ∧ p 1 ∧ p 2 := by
  constructor
  · exact fun h => ⟨h _,h _,h _⟩
  rintro ⟨h,g,l⟩ i
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> assumption

def col (D : Fin a → J → ℕ) (j : J) : Fin (a+1) → ℕ :=
  Fin.lastCases 0 (fun i => D i j)

def mat [DecidableEq J] (D : Fin a → J → ℕ) : Eqn a J → Var a J → ℕ
  | .inl j => sep (col D j) (sep (atom j) 0)
  | .inr (.inl i) => sep (atom i.succ) (sep (D i) (atom 1))
  | .inr (.inr l) => three
      (sep 0 (sep 1 (three 1 1 0)))
      (sep 0 (sep 0 (three 1 0 1)))
      (sep 0 (sep 0 (three 0 1 1))) l

omit [Fintype J] in
lemma mat_binary [DecidableEq J] (hb : Binary D) : Binary (mat D) := by
  rintro (j|(i|l)) (t|(u|v))
  · induction t using Fin.lastCases with
    | last => simp [mat,sep,col]
    | cast i => simpa [mat,sep,col] using hb i j
  · exact atom_le _ _
  · exact Nat.zero_le _
  · exact atom_le _ _
  · exact hb i u
  · exact atom_le _ _
  all_goals
    simp only [mat,three]
    split_ifs <;> simp [sep,three] <;> split_ifs <;> decide

def ys (z : Var a J → ℤ) (i : Fin (a+1)) := z (.inl i)
def xs (z : Var a J → ℤ) (j : J) := z (.inr (.inl j))
def aux (z : Var a J → ℤ) (l : Fin 3) := z (.inr (.inr l))

def proj (D : Fin a → J → ℕ) (y : Fin (a+1) → ℤ) (j : J) :=
  ∑ i,(D i j:ℤ)*y i.castSucc

def System (D : Fin a → J → ℕ) (y : Fin (a+1) → ℤ) (x : J → ℤ) (u : Fin 3 → ℤ) : Prop :=
  (x = -proj D y) ∧ (∀ i : Fin a, y i.succ + (dot (D i) x + u 1)=0) ∧
    (∑ j,x j) + (u 0+u 1)=0 ∧ u 0+u 2=0 ∧ u 1+u 2=0

omit [Fintype J] in
lemma dot_col (D : Fin a → J → ℕ) (j : J) (y : Fin (a+1) → ℤ) :
    dot (col D j) y = proj D y j := by
  simp [dot,Fin.sum_univ_castSucc,col,proj]

lemma mat_equations [DecidableEq J] (D : Fin a → J → ℕ) (z : Var a J → ℤ) :
    (∀ i,irow (mat D) z i=0) ↔ System D (ys z) (xs z) (aux z) := by
  change (∀ i,dot (mat D i) z=0) ↔ _
  have h : ∀ v : Fin 3 → ℤ, ∀ b c d : ℕ,
      dot (three b c d) v = b*v 0+c*v 1+d*v 2 := by
    intros; simp [dot,Fin.sum_univ_three,three]
  have h' (v : J → ℤ) : dot 1 v = ∑ j,v j := by simp [dot]
  rw [Sum.forall,Sum.forall,all_three]
  simp only [mat,three_zero,three_one,three_two,dot_sep,dot_zero,dot_col,dot_atom,h,h',zero_add,add_zero,one_mul,zero_mul,
    Nat.cast_zero,Nat.cast_one]
  change ((∀ j,proj D (ys z) j + xs z j=0) ∧
    (∀ i : Fin a,ys z i.succ+(dot (D i) (xs z)+aux z 1)=0) ∧
    (∑ j,xs z j) + (aux z 0+aux z 1)=0 ∧ aux z 0+aux z 2=0 ∧ aux z 1+aux z 2=0) ↔ _
  unfold System
  apply and_congr_left'
  rw [funext_iff]
  exact forall_congr' fun j => by simp only [Pi.neg_apply];omega

def drift (R : ℕ) (y : Fin (a+1) → ℤ) := (R:ℤ) * ∑ i : Fin a,y i.castSucc

lemma proj_total (h : Design R D) (y : Fin (a+1) → ℤ) :
    (∑ j,proj D y j)=2*drift R y := by
  unfold proj drift
  rw [Finset.sum_comm,← mul_assoc,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul,h.2.1]

lemma proj_dot (h : Design R D) (y : Fin (a+1) → ℤ) (i : Fin a) :
    dot (D i) (proj D y)=drift R y + R * y i.castSucc := by
  unfold dot proj drift
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ l : Fin a,dot (D i) (liftN (D l)) * y l.castSucc := by
      apply Finset.sum_congr rfl
      intro l _
      simp [dot,liftN,Finset.sum_mul,mul_assoc]
    _ = _ := by simp [h.2.2,add_mul,ite_mul,Finset.sum_add_distrib]

lemma dot_neg (p : J → ℕ) (x : J → ℤ) : dot p (-x) = -dot p x := by
  simp [dot,Finset.sum_neg_distrib]

lemma system_iff (h : Design R D) (y : Fin (a+1) → ℤ) (x : J → ℤ) (u : Fin 3 → ℤ) :
    System D y x u ↔ x= -proj D y ∧ (∀ i : Fin a, y i.succ=R*y i.castSucc) ∧
      u=three (drift R y) (drift R y) (-drift R y) := by
  unfold System
  constructor
  · rintro ⟨rfl,hy,hu,h₀,h₁⟩
    simp only [Pi.neg_apply,Finset.sum_neg_distrib,proj_total h] at hu
    refine ⟨rfl,?_,?_⟩
    · intro i
      have he := hy i
      rw [dot_neg,proj_dot h] at he
      omega
    rw [funext_iff,all_three,three_zero,three_one,three_two]
    omega
  rintro ⟨rfl,hy,rfl⟩
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro i
    rw [dot_neg,proj_dot h,hy,three_one]
    omega
  · simp only [Pi.neg_apply,Finset.sum_neg_distrib,proj_total h,three_zero,three_one]
    omega
  · rw [three_zero,three_two];omega
  rw [three_one,three_two];omega

def powers (a R W : ℕ) (i : Fin (a+1)) := (↑(W*R^i.val):ℤ)

def block (D : Fin a → J → ℕ) (R W : ℕ) : Var a J → ℤ :=
  let y := powers a R W
  let v := drift R y
  sep y (sep (-proj D y) (three v v (-v)))

omit [Fintype J] in
lemma head_block (D : Fin a → J → ℕ) (R W : ℕ) :
    block D R W (.inl 0) = (W:ℤ) := by simp [block,sep,powers]

lemma block_sol [DecidableEq J] (h : Design R D) (W : ℕ) :
    ∀ i,irow (mat D) (block D R W) i=0 := by
  rw [mat_equations,system_iff h]
  refine ⟨rfl,?_,rfl⟩
  intro i
  change powers a R W i.succ=R*powers a R W i.castSucc
  simp only [powers,Fin.val_succ,Fin.val_castSucc,pow_succ,Nat.cast_mul]
  ring

lemma block_unique [DecidableEq J] (h : Design R D) (q : Var a J → ℤ)
    (hz : q (.inl 0)=0) (hq : ∀ i, irow (mat D) q i=0) : q=0 := by
  rw [mat_equations,system_iff h] at hq
  obtain ⟨hx,hy,hu⟩ := hq
  have he : ys q = 0 := by
    funext i
    induction i using Fin.induction with
    | zero => exact hz
    | succ i ih => rw [hy,ih];simp
  have hx' : xs q=0 := by
    rw [hx,he]; funext j; simp [proj]
  have hu' : aux q=0 := by
    rw [hu,he]; funext i; simp [three,drift]
  funext l
  rcases l with i|(j|l)
  · exact congrFun he i
  · exact congrFun hx' j
  exact congrFun hu' l

lemma block_based [DecidableEq J] (h : Design R D) (W : ℕ) :
    Based (mat D) (block D R W) (.inl 0) := by
  refine ⟨block_sol h W,?_⟩
  intro c q hz hq
  apply sub_eq_zero.mp
  apply block_unique h
  · simp [times,hz]
  intro i
  rw [irow_sub,irow_times,hq,block_sol h,mul_zero,sub_zero]

lemma block_mass (h : Design R D) (W : ℕ) :
    (negMass (block D R W) : ℤ) = 3*drift R (powers a R W) := by
  let y := powers a R W
  let v := drift R y
  have hy (i : Fin (a+1)) : 0 ≤ y i := Int.natCast_nonneg _
  have hv : 0 ≤ v := mul_nonneg (Int.natCast_nonneg _)
    (Finset.sum_nonneg (fun i _ => hy i.castSucc))
  have hx (j : J) : 0≤proj D y j := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Int.natCast_nonneg _) (hy i.castSucc)
  change (negMass (sep y (sep (-proj D y) (three v v (-v)))):ℤ) = 3*v
  unfold negMass
  rw [Nat.cast_sum,Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_three]
  simp only [sep,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,three_zero,three_one,three_two,neg_neg]
  have hy' (i : Fin (a+1)) : (-y i).toNat=0 := Int.toNat_of_nonpos (by have := hy i;omega)
  simp only [hy',Nat.cast_zero,Finset.sum_const_zero,zero_add,Int.toNat_of_nonneg (hx _),
    Int.toNat_of_nonneg hv,Int.toNat_of_nonpos (show -v≤0 by omega),proj_total h]
  dsimp [v]
  omega

lemma geom (R a : ℕ) (hr : 2≤R) :
    R * (∑ i ∈ Finset.range a,R^i) ≤ 2*R^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ,pow_succ,Nat.mul_add]
    have he := Nat.mul_le_mul_left (R^a) hr
    rw [Nat.mul_comm R (R^a)]
    omega

lemma block_bound (h : Design R D) (hr : 2≤R) (W : ℕ) :
    negMass (block D R W) ≤ 6*(W*R^a) := by
  apply Int.ofNat_le.mp
  rw [block_mass h]
  have he : drift R (powers a R W) =
      (↑(W*(R * ∑ i ∈ Finset.range a,R^i)):ℤ) := by
    unfold drift
    simp only [powers,Fin.val_castSucc,← Nat.cast_sum,← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun i => R^i)]
    rw [← Nat.cast_mul]
    congr 1
    ring
  rw [he,← Nat.cast_ofNat (n:=3),← Nat.cast_mul]
  apply Int.ofNat_le.mpr
  have hd := Nat.mul_le_mul_left W (geom R a hr)
  rw [show W*(2*R^a) = 2*(W*R^a) by ring] at hd
  exact (Nat.mul_le_mul_left 3 hd).trans_eq (by ring)

end Block

section Iteration

variable {a R : ℕ}

def lastBit (b : ℕ) (p : Fin (a+1) → ℕ) : Fin (a+1+1) → ℕ := Fin.lastCases b p

lemma pick_last (hp : pick (powers a R W) z) {b : ℕ} (hb : b≤1) :
    pick (powers (a+1) R W) (z+(b:ℤ)*(↑(W*R^(a+1)):ℤ)) := by
  obtain ⟨p,hp,rfl⟩ := hp
  refine ⟨lastBit b p,?_,?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa [lastBit] using hb
    | cast i => simpa [lastBit] using hp i
  unfold dot
  rw [Fin.sum_univ_castSucc]
  simp [lastBit,powers]

lemma Full.grow (h : Full S k W) (h₀ : (0:ℤ)∈S) (hw : 0<W) (a : ℕ) :
    ∃ T, (0:ℤ)∈T ∧ Full T k (W*(2^k)^a) ∧
      ∀ z∈plus T (↑(W*(2^k)^a)), ∃ v∈S, ∃ b, pick (powers a (2^k) W) b ∧ z=v+b := by
  induction a with
  | zero =>
    rw [pow_zero,mul_one]
    refine ⟨S,h₀,h,?_⟩
    rintro z (hz|⟨v,hv,rfl⟩)
    · exact ⟨z,hz,0,⟨0,fun _ => by simp,dot_zero _⟩,by simp⟩
    refine ⟨v,hv,W,⟨1,fun _ => le_rfl,?_⟩,rfl⟩
    simp [dot,powers]
  | succ a ih =>
    obtain ⟨T,ht,hT,hp⟩ := ih
    refine ⟨plus T (↑(W*(2^k)^a)),plus₀ _ _ ht,?_,?_⟩
    · rw [show W*(2^k)^(a+1)=2^k*(W*(2^k)^a) by ring]
      exact hT.next (Nat.mul_pos hw (Nat.pow_pos (Nat.pow_pos (by decide))))
    rintro z (hz|⟨v,hv,rfl⟩)
    · obtain ⟨v,hv,b,hb,rfl⟩ := hp z hz
      exact ⟨v,hv,b,by simpa using pick_last hb (b:=0) (by decide),rfl⟩
    obtain ⟨u,hu,b,hb,rfl⟩ := hp v hv
    refine ⟨u,hu,b+(↑(W*(2^k)^(a+1))),?_,add_assoc _ _ _⟩
    simpa using pick_last hb (b:=1) le_rfl

lemma pick_block {D : Fin a → J → ℕ} (h : pick (powers a R W) z) :
    pick (block D R W) z := by
  let v := drift R (powers a R W)
  let g := sep (-proj D (powers a R W)) (three v v (-v))
  have h₀ : pick g 0 := ⟨0,fun _ => by simp,dot_zero _⟩
  rw [← add_zero z]
  exact pick_sep h h₀

lemma Ready.step (h : Ready s d k W) (hd : d≤13*W) (hw : 0<W)
    (hk : 0<k) (a : ℕ) (ha : a+1=4*2^k) :
    ∃ d' ≤ 13*(W*(2^k)^a), Ready (s+(2*a+6)) d' k (W*(2^k)^a) := by
  classical
  obtain ⟨S,h₀,hf,hs⟩ := h
  obtain ⟨J,ι,D,hJ,hD⟩ := design_exists k ha
  obtain ⟨T,ht,hT,hp⟩ := hf.grow h₀ hw a
  have hc : Fintype.card (Eqn a J)+2=2*a+6 := by
    simp only [Eqn,Fintype.card_sum,Fintype.card_fin,hJ]
    omega
  have hr : 2≤2^k := (show 2≤2^1 by decide).trans (Nat.pow_le_pow_right (by decide) hk)
  have hq : 2≤(2^k)^a := by
    have ha' : 1≤a := by omega
    exact hr.trans (by simpa using Nat.pow_le_pow_right (by omega : 0<2^k) ha')
  have hx := Nat.mul_le_mul_left W hq
  have hy := block_bound hD hr W
  refine ⟨d+W+negMass (block D (2^k) W),by omega,T,ht,hT,?_⟩
  rw [← hc,← Nat.add_assoc]
  refine hs.append_block (plus₀ _ _ h₀) (plus₂ h₀ _) (mat_binary hD.1)
    (block_based hD W) (head_block D _ _) ?_
  intro z hz
  obtain ⟨v,hv,b,hb,he⟩ := hp z hz
  exact ⟨v,plus₀ _ _ hv,b,pick_block hb,he⟩

lemma ready_blocks (k a : ℕ) (hk : 0<k) (ha : a+1=4*2^k) (m : ℕ) :
    ∃ d ≤ 13*2^(m*a*k), Ready (2+m*(2*a+6)) d k (2^(m*a*k)) := by
  induction m with
  | zero =>
    simp only [zero_mul,pow_zero,mul_one,add_zero]
    exact ⟨1,by decide,{0},by simp,Full.one k,by simpa using initial⟩
  | succ m ih =>
    obtain ⟨d,hd,h⟩ := ih
    have he : 2^((m+1)*a*k)=2^(m*a*k)*(2^k)^a := by
      rw [← pow_mul,← pow_add];congr 1;ring
    rw [he,Nat.succ_mul m (2*a+6),← Nat.add_assoc]
    exact h.step hd (Nat.pow_pos (by decide)) hk a ha

/-- Explicit Walsh upper bound, valid without any limit theorem or
determinant-spectrum assumption. A block has 2a+6 new rows and yields
a·k bits; the endpoint correction costs at most 4k+2+3l additional rows. -/
theorem walsh_upper (k a m l : ℕ) (hk : 0<k) (ha : a+1=4*2^k) {n : ℕ}
    (hl : (13+k)*2^(m*a*k)≤n) (hu : n<2^(l+m*a*k)) :
    t n ≤ 2+m*(2*a+6)+4*k+2+3*l := by
  obtain ⟨d,hd,h⟩ := ready_blocks k a hk ha m
  rw [Nat.add_mul] at hl
  rw [pow_add] at hu
  exact h.finish (Nat.pow_pos (by decide)) (by have := Nat.pow_pos (n:=m*a*k) (by decide : 0<2);omega)
    (by omega) hu

end Iteration

end BinaryDiscrepancy.Walsh
