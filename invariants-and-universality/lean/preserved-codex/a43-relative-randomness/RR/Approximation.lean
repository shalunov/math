import RR.Prediction
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
namespace RR.Prediction
noncomputable section
open scoped Classical
local notation "R" => ActualTotalRecursiveIn
variable {O : Set (ℕ →. ℕ)} {x y z : Tape} {k m q s : ℕ → ℕ}
variable {B K : ℕ → ℕ → Prop}

def approx (B : ℕ → ℕ → Prop) (s : ℕ) : Tape := fun i => decide (∃ j < s, B i j)

def first (K : ℕ → ℕ → Prop) (k s : ℕ) := K k s ∧ ∀ u < s, ¬ K k u

def agrees (B : ℕ → ℕ → Prop) (s q : ℕ) :=
  ∀ i < s, tapeNat (approx B s) i = tapeNat q.testBit i

def predicts (c : Expr) (k m s q : ℕ) :=
  ∀ i < k+2, ∃ t < s, Valid q.testBit t ∧ row t (tag c) i (tapeNat m.testBit i)

def guess (B K : ℕ → ℕ → Prop) (c : Expr) (k m : ℕ) :=
  ∃ s q, first K k s ∧ agrees B s q ∧ predicts c k m s q

def dec (O : Set (ℕ →. ℕ)) (B : ℕ → ℕ → Prop) :=
  Check O (fun p => B p.unpair.1 p.unpair.2)

theorem dec.use (b : dec O B) {i j : ℕ → ℕ} (hi : R O i) (hj : R O j) :
    Check O (fun n => B (i n) (j n)) := by
  unfold dec at b
  simpa only [Nat.unpair_pair] using b.reindex (hi.pair hj)

theorem approx_r (b : dec O B) (hs : R O s) (hi : R O k) :
    R O (fun n => tapeNat (approx B (s n)) (k n)) := by
  have d : Check O (fun n => ∃ j < s n, B (k n) j) :=
    Check.ex hs (b.use (hi.comp .left) .right)
  unfold Check at d
  convert d using 1
  funext n
  by_cases h : ∃ j < s n, B (k n) j <;> simp [tapeNat,approx,flag,h]

theorem first_check (u : dec O K) (hk : R O k) (hs : R O s) :
    Check O (fun n => first K (k n) (s n)) :=
  (u.use hk hs).and (Check.all hs (u.use (hk.comp .left) .right).not)

theorem agrees_check (b : dec O B) (hs : R O s) (hq : R O q) :
    Check O (fun n => agrees B (s n) (q n)) :=
  Check.all hs (Check.eq (approx_r b (hs.comp .left) .right) (digit_r (hq.comp .left) .right))

theorem predicts_check (c : Expr) (hk : R O k) (hm : R O m) (hs : R O s) (hq : R O q) :
    Check O (fun n => predicts c (k n) (m n) (s n) (q n)) := by
  unfold predicts
  apply Check.all (hk.sum (.const 2))
  apply Check.ex (hs.comp .left)
  exact (valid_mask (hq.comp (projL .left)) .right).and
    (check_row .right (.const _) (projR .left) (digit_r (hm.comp (projL .left)) (projR .left)))

theorem guess_semi (b : dec O B) (u : dec O K) (c : Expr) :
    Semi O (fun p => guess B K c p.unpair.1 p.unpair.2) := by
  unfold guess
  apply semi_ex
  apply semi_ex
  exact semi_check ((first_check u (projL (projL .left)) (projR .left)).and
    ((agrees_check b (projR .left) .right).and
    (predicts_check c (projL (projL .left)) (projR (projL .left)) (projR .left) .right)))

theorem first_unique {i j k : ℕ} (a : first K k i) (b : first K k j) : i = j :=
  le_antisymm (le_of_not_gt fun h => a.2 j h b.1) (le_of_not_gt fun h => b.2 i h a.1)

theorem same_bit {a b : Bool} (e : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

theorem guess_unique (B K : ℕ → ℕ → Prop) (c : Expr) (k a b : ℕ)
    (h : guess B K c k a) (u : guess B K c k b) : word k a = word k b := by
  obtain ⟨s,q,hf,hq,hp⟩ := h
  obtain ⟨r,v,uf,uv,up⟩ := u
  obtain rfl := first_unique hf uf
  apply prefix_eq
  intro i hi
  obtain ⟨t,ht,vt,rt⟩ := hp i hi
  obtain ⟨w,hw,vw,rw⟩ := up i hi
  have f := (records_exact (approx B s) c i _).mp
    ⟨t,valid_transfer vt (fun j hj => (hq j (hj.trans ht)).symm),rt⟩
  have g := (records_exact (approx B s) c i _).mp
    ⟨w,valid_transfer vw (fun j hj => (uv j (hj.trans hw)).symm),rw⟩
  have e := evaluates_unique f g
  exact same_bit e

/-- A stage with certified answers on all queried initial segments. -/
def ready (B : ℕ → ℕ → Prop) (c : Expr) (y z : Tape) (k s : ℕ) :=
  ∀ i < k+2, ∃ t < s, Valid y t ∧ row t (tag c) i (tapeNat z i) ∧
    ∀ j < t, tapeNat (approx B s) j = tapeNat y j

theorem ready_check (b : dec (tapeOracle y) B) (c : Expr) (zle : ActualTuringLe z y) :
    dec (tapeOracle y) (ready B c y z) := by
  unfold dec ready
  apply Check.all (.sum .left (.const 2))
  apply Check.ex (projR .left)
  apply Check.and (check_valid .right)
  apply Check.and (check_row .right (.const _) (projR .left)
    (ActualTotalRecursiveIn.comp zle (projR .left)))
  apply Check.all .right
  exact Check.eq (approx_r b (projR (projL (projL .left))) .right) (lookup .right)

def codes (B : ℕ → ℕ → Prop) (y : Tape) := ∀ i, y i = true ↔ ∃ n, B i n

theorem stable (h : codes B y) {s t i : ℕ} (le : s ≤ t)
    (u : tapeNat (approx B s) i = tapeNat y i) :
    tapeNat (approx B t) i = tapeNat y i := by
  have e : approx B s i = y i := same_bit u
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro v
    obtain ⟨j,_,b⟩ := of_decide_eq_true v
    exact (h i).mpr ⟨j,b⟩
  intro v
  obtain ⟨j,l,b⟩ := of_decide_eq_true (e.trans v)
  exact decide_eq_true ⟨j,l.trans_le le,b⟩

theorem settled (h : codes B y) (n : ℕ) :
    ∃ s, ∀ i < n, tapeNat (approx B s) i = tapeNat y i := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih
    have f : ∃ t, tapeNat (approx B t) n = tapeNat y n := by
      by_cases e : y n = true
      · obtain ⟨j,hj⟩ := (h n).mp e
        have u : ∃ w < j+1, B n w := ⟨j,by omega,hj⟩
        exact ⟨j+1,congrArg Bool.toNat ((decide_eq_true u).trans e.symm)⟩
      exact ⟨0,by simp [tapeNat,approx,Bool.eq_false_iff.mpr e]⟩
    obtain ⟨t,ht⟩ := f
    refine ⟨max s t,fun i hi => ?_⟩
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|lt
    · exact stable h (le_max_right _ _) ht
    exact stable h (le_max_left _ _) (hs i lt)

theorem ready_exists (h : codes B y) {c : Expr}
    (e : ∀ i, Evaluates (tapeNat y) c i (tapeNat z i)) (k : ℕ) :
    ∃ s, ready B c y z k s := by
  have u (n : ℕ) : ∃ m, ∀ i < n, ∃ t < m, Valid y t ∧ row t (tag c) i (tapeNat z i) := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨m,hm⟩ := ih
      obtain ⟨t,ht,r⟩ := (records_exact _ _ _ _).mpr (e n)
      refine ⟨m+t+1,fun i hi => ?_⟩
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|lt
      · exact ⟨t,by omega,ht,r⟩
      obtain ⟨l,hl,w⟩ := hm i lt
      exact ⟨l,by omega,w⟩
  obtain ⟨m,hm⟩ := u (k+2)
  obtain ⟨s,hs⟩ := settled h m
  refine ⟨max m s,fun i hi => ?_⟩
  obtain ⟨t,ht,vt,r⟩ := hm i hi
  exact ⟨t,ht.trans_le (le_max_left _ _),vt,r,fun j hj =>
    stable h (le_max_right _ _) (hs j (hj.trans ht))⟩

theorem late_hit (h : codes B y) {c : Expr} {k s u : ℕ}
    (r : ready B c y z k s) (le : s ≤ u) (f : first K k u) :
    z ∈ hits (guess B K c) k := by
  obtain ⟨m,_,hm⟩ := bit_cover z (k+2)
  obtain ⟨q,_,hq⟩ := bit_cover (approx B u) u
  refine ⟨m,⟨u,q,f,fun i hi => congrArg Bool.toNat (hq i hi).symm,fun i hi => ?_⟩,?_⟩
  · obtain ⟨t,ht,v,p,g⟩ := r i hi
    refine ⟨t,ht.trans_le le,valid_transfer v (fun j hj => ?_),?_⟩
    · exact (stable h le (g j hj)).symm.trans
        (congrArg Bool.toNat (hq j ((hj.trans ht).trans_le le)).symm)
    simpa only [tapeNat,hm i hi] using p
  change tapePrefix z (word k m).length = word k m
  rw [word,prefix_length]
  exact prefix_eq fun i hi => (hm i hi).symm

end
end RR.Prediction
