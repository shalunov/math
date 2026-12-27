import IUSaturation

/-! An all-depth balanced preword program with two successive Feldman scales.
The fallback makes the provider total on arbitrary numerical inputs.
The proof of the row recurrence excludes the fallback on every realized stage. -/
noncomputable section
open Function Equiv Filter Topology
namespace ToralAbC.Symbolic.Rule
open Expansion

variable (n : ℕ) (a : Angle) (s : Pos) (past : List (Pos × Pos × Pos))

def slots := width (shape n) (Twist.blocks n a.q) (Rows.count n s.val)
def labelled (h : letters (shape n) = s.val)
    (w : Word Bits (n+1)) (j : Fin (s.val*2)) (i : Fin (Twist.blocks n a.q * slots n a s)) :=
  finCongr h (Saturation.word (D := Twist.blocks n a.q) h w j i)

def refined (h : letters (shape n) = s.val) : Words Bits n a s where
  c := ⟨slots n a s,width_pos _ _ _⟩
  mult := by change s.val^2 ∣ slots n a s; rw [← h];exact width_dvd _ _ _
  ratio := ⟨2,by decide⟩
  even := ⟨s.val,by simp [mul_two]⟩
  lower := 9*(Rows.prevEll past)^2+2
  divisor := ⟨1,by decide⟩
  letters w z := labelled n a s h w z.2 z.1
  uniform w := by
    intro j t
    have hv := ((Saturation.uniform (D := Twist.blocks n a.q) h w j).rename (finCongr h)) t
    rw [Fintype.card_fin,Fintype.card_fin] at hv
    exact Nat.eq_div_of_mul_eq_left s.property.ne' hv

def step : Words Bits n a s :=
  if h : letters (shape n) = s.val then refined n a s past h else Rows.nextWords n a s past

def book : Book Bits := ⟨⟨0,1,by decide,by decide⟩,⟨2^12,by decide⟩,step⟩

theorem ratio : (step n a s past).ratio.val = 2 := by unfold step; split <;> rfl
theorem lower : (step n a s past).lower = 9*(Rows.prevEll past)^2+2 := by
  unfold step; split <;> rfl

abbrev recipe (e : Tolerances) := book.path e
abbrev phase (e : Tolerances) (n : ℕ) := (recipe e).phase e n
abbrev rule (e : Tolerances) (n : ℕ) := book.entry e n
abbrev height (e : Tolerances) (n : ℕ) := (phase e n).s.val
abbrev angle (e : Tolerances) (n : ℕ) := (phase e n).a
abbrev stripes (e : Tolerances) (n : ℕ) := Twist.blocks n (angle e n).q
abbrev copies (e : Tolerances) (n : ℕ) := (rule e n).ratio.val
abbrev columns (e : Tolerances) (n : ℕ) := (rule e n).c.val
abbrev ell (e : Tolerances) (n : ℕ) := ((recipe e).ell e n).val
abbrev length (e : Tolerances) (n : ℕ) := stripes e n * columns e n

variable (e : Tolerances)

theorem two : copies e n = 2 := ratio n (angle e n) (phase e n).s (phase e n).past

theorem height_next : height e (n+1) = height e n * copies e n := by
  unfold height phase
  rw [Recipe.recurrence]
  rfl

theorem height_exact (n : ℕ) : height e n = 2^(12+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [height_next,ih,two,← Nat.add_assoc,pow_succ]

theorem realized : letters (shape n) = height e n :=
  (alphabet_size n).trans (height_exact e n).symm

theorem realized_rule : rule e n =
    refined n (angle e n) (phase e n).s (phase e n).past (realized n e) := by
  change step n (angle e n) (phase e n).s (phase e n).past = _
  unfold step
  split
  · rfl
  · next hn => exact False.elim (hn (realized n e))

theorem growing : Tendsto (height e) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop b] with n hn
  rw [height_exact]
  exact (hn.trans (Nat.le_add_left _ 12)).trans Nat.lt_two_pow_self.le

theorem ell_bound : 9*(Rows.prevEll (phase e n).past)^2 + 2 ≤ ell e n := by
  have h := ((recipe e).parameters e n).1
  change (step n (angle e n) (phase e n).s (phase e n).past).lower ≤ _ at h
  rwa [lower] at h

theorem ell_two : 2 ≤ ell e n := (Nat.le_add_left _ _).trans (ell_bound n e)
theorem fast : 9*(ell e n)^2+2 ≤ ell e (n+1) := by
  have h := ell_bound (n+1) e
  unfold phase at h
  rw [Recipe.recurrence] at h
  exact h

/-- The three combinatorial conditions, including cyclic adjacency and all shifts
of the half-length readability test. -/
def Criteria (F : Words Bits n a s) :=
  (∀ w, Balanced (F.letters w)) ∧
  (∀ w w' j j', (∀ i, F.letters w (i,j) = F.letters w' (i,j')) → w = w' ∧ j = j') ∧
  (∀ w j (d : Fin (Twist.blocks n a.q)) (x y : Fin s.val),
    Fintype.card {c : Fin F.c.val //
      (F.letters w (finProdFinEquiv (d,c),j),
       F.letters w (finProdFinEquiv (finRotate _ d,c),j)) = (x,y)} = F.c.val / s.val^2) ∧
  (∀ w w' j j' (u m : ℕ), 0 < u → (hend : u+m ≤ Twist.blocks n a.q * F.c.val) →
    Twist.blocks n a.q * F.c.val / 2 ≤ m →
    ∃ i : Fin m, F.letters w (⟨u+i.val,(Nat.add_lt_add_left i.isLt _).trans_le hend⟩,j) ≠
      F.letters w' (⟨i.val,i.isLt.trans_le ((Nat.le_add_left _ _).trans hend)⟩,j'))

theorem even_stripes : Even (Twist.blocks n a.q) := by
  rw [Twist.blocks_eq]
  exact ⟨2*Twist.M n a.q,by ring⟩

theorem refined_criteria (h : letters (shape n) = s.val) :
    Criteria n a s (refined n a s past h) := by
  let p := finCongr h
  have hd := Rows.blocks_ge n a
  refine ⟨(refined n a s past h).uniform,?_,?_,?_⟩
  · intro w w' j j' he
    exact Saturation.injective h hd (funext fun i => p.injective (he i))
  · intro w j d x y
    have hh := Saturation.joint h (even_stripes n a) w j d
    have ht := (hh.rename (prodCongr p p)) (x,y)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← sq] at ht
    exact Nat.eq_div_of_mul_eq_left (pow_pos s.property 2).ne' ht
  · intro w w' j j' u m hu hend hm
    obtain ⟨i,hi⟩ := Saturation.overlap h hd w w' j j' hu hend hm
    exact ⟨i,fun h' => hi (p.injective h')⟩

theorem stage_criteria : Criteria n (angle e n) (phase e n).s (rule e n) := by
  rw [realized_rule]
  exact refined_criteria _ _ _ _ _

end ToralAbC.Symbolic.Rule

namespace ToralAbC.Symbolic.Rule
open Expansion Branch

def Skew (n : ℕ) (a : Angle) (s : Pos) (F : Words Bits n a s) :=
  ∀ (w : Word Bits (n+1)) (r : ℕ),
  ∃ (U : GroupAt w r → Perm (Fin (s.val*F.ratio.val))) (V : GroupAt w r → Perm (Fin s.val)),
    U 0 = Equiv.refl _ ∧ V 0 = Equiv.refl _ ∧
    (∀ g t, U (g+t) = (U t).trans (U g) ∧ V (g+t) = (V t).trans (V g)) ∧
    (∀ g t j, U g j = U t j → g = t) ∧ (∀ g t x, V g x = V t x → g = t) ∧
    ∀ g j i, F.letters w (i,U g j) = V g (F.letters w (Feldman.order (odd g.val) i,j))

theorem refined_skew (n : ℕ) (a : Angle) (s : Pos) (past : List (Pos × Pos × Pos))
    (h : letters (shape n) = s.val) : Skew n a s (refined n a s past h) := by
  intro w r
  let p := finCongr h
  let V := fun g : GroupAt w r => p.symm.trans ((action w r g).trans p)
  refine ⟨Saturation.move h w r,V,Saturation.zero h w r,?_,?_,
    Saturation.free h w r,?_,?_⟩
  · apply Equiv.ext;intro x;simp [V,act_zero]
  · intro g t
    refine ⟨Saturation.add h w r g t,?_⟩
    apply Equiv.ext;intro x;simp [V,act_add]
  · intro g t x he
    exact Branch.free w r g t (p.symm x) (p.injective he)
  · intro g j i
    change p (Saturation.word h w (Saturation.move h w r g j) i) =
      p (action w r g (p.symm (p (Saturation.word h w j (Feldman.order (odd g.val) i)))))
    refine (congrArg p (Saturation.skew (D := Twist.blocks n a.q) h w r g j i)).trans ?_
    exact congrArg (fun x => p (action w r g x)) (p.symm_apply_apply _).symm

theorem stage_skew (n : ℕ) (e : Tolerances) :
    Skew n (angle e n) (phase e n).s (rule e n) := by
  rw [realized_rule]
  exact refined_skew _ _ _ _ _

end ToralAbC.Symbolic.Rule

namespace ToralAbC.Symbolic.Rule

def Asymmetric (n : ℕ) (a : Angle) (s : Pos) (F : Words Bits n a s) :=
  ∀ w j, ¬ ∀ i, F.letters w (i,j) = F.letters w (i.rev,j)

theorem stage_asymmetry (n : ℕ) (e : Tolerances) :
    Asymmetric n (angle e n) (phase e n).s (rule e n) := by
  rw [realized_rule]
  intro w j he
  exact Saturation.asymmetric (realized n e) (Rows.blocks_ge n (angle e n)) w j
    (fun i => (finCongr (realized n e)).injective (he i))

end ToralAbC.Symbolic.Rule
