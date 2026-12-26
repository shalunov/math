import IUYuFiniteArithmetic

open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode originalFairPrefix844)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat tapeOracle ActualTuringLe)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness

namespace InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
noncomputable section
open scoped Classical

/-- Numerical syntax tags used only to address rows of a finite computation.
    Tests and jump queries use the original denotation and indices. -/
def tag : Expr → ℕ
  | .zero => Nat.pair 0 0
  | .succ => Nat.pair 1 0
  | .left => Nat.pair 2 0
  | .right => Nat.pair 3 0
  | .oracle => Nat.pair 4 0
  | .pair a b => Nat.pair 5 (Nat.pair (tag a) (tag b))
  | .comp a b => Nat.pair 6 (Nat.pair (tag a) (tag b))
  | .prim a b => Nat.pair 7 (Nat.pair (tag a) (tag b))
  | .mu a => Nat.pair 8 (Nat.pair (tag a) 0)

def row (t e i v : ℕ) := t.testBit (Nat.pair e (Nat.pair i v)) = true

theorem bit_bound {t i : ℕ} (h : t.testBit i = true) : i < t := by
  by_contra! hle
  have hlt := hle.trans_lt (Nat.lt_two_pow_self (n:=i))
  rw [Nat.testBit_lt_two_pow hlt] at h
  contradiction

theorem row_bound {t e i v : ℕ} (h : row t e i v) : v < t :=
  lt_of_le_of_lt ((Nat.right_le_pair i v).trans (Nat.right_le_pair e _)) (bit_bound h)

def rule (x : Tape) (t e i v : ℕ) : Prop :=
  let op := e.unpair.1
  let a := e.unpair.2.unpair.1
  let b := e.unpair.2.unpair.2
  (op = 0 ∧ v = 0) ∨ (op = 1 ∧ v = i+1) ∨
  (op = 2 ∧ v = i.unpair.1) ∨ (op = 3 ∧ v = i.unpair.2) ∨
  (op = 4 ∧ v = tapeNat x i) ∨
  (op = 5 ∧ row t a i v.unpair.1 ∧ row t b i v.unpair.2) ∨
  (op = 6 ∧ ∃ z < t, row t b i z ∧ row t a z v) ∨
  (op = 7 ∧ ((i.unpair.2 = 0 ∧ row t a i.unpair.1 v) ∨
    (0 < i.unpair.2 ∧ ∃ z < t,
      row t e (Nat.pair i.unpair.1 (i.unpair.2-1)) z ∧
      row t b (Nat.pair i.unpair.1 (Nat.pair (i.unpair.2-1) z)) v))) ∨
  (op = 8 ∧ row t a (Nat.pair i v) 0 ∧
    ∀ j < v, ∃ z < t, 0 < z ∧ row t a (Nat.pair i j) z)

def Valid (x : Tape) (t : ℕ) := ∀ e i v, row t e i v → rule x t e i v
def records (x : Tape) (e i v : ℕ) := ∃ t, Valid x t ∧ row t e i v

variable {x : Tape} {s t e i v : ℕ}
def Included (s t : ℕ) := ∀ j, s.testBit j = true → t.testBit j = true

theorem Included.row_up (h : Included s t) (r : row s e i v) : row t e i v := h _ r

theorem rule_up (h : Included s t) (r : rule x s e i v) : rule x t e i v := by
  have ht := Nat.le_of_testBit h
  unfold rule at *
  dsimp only at *
  rcases r with r|r|r|r|r|⟨k,p,q⟩|⟨k,z,hz,p,q⟩|⟨k,r⟩|⟨k,p,q⟩
  · exact .inl r
  · exact .inr (.inl r)
  · exact .inr (.inr (.inl r))
  · exact .inr (.inr (.inr (.inl r)))
  · exact .inr (.inr (.inr (.inr (.inl r))))
  · right; right; right; right; right; left
    exact ⟨k,h.row_up p,h.row_up q⟩
  · right; right; right; right; right; right; left
    exact ⟨k,z,hz.trans_le ht,h.row_up p,h.row_up q⟩
  · right; right; right; right; right; right; right; left
    refine ⟨k,?_⟩
    rcases r with ⟨l,p⟩ | ⟨l,z,hz,p,q⟩
    · exact .inl ⟨l,h.row_up p⟩
    exact .inr ⟨l,z,hz.trans_le ht,h.row_up p,h.row_up q⟩
  · right; right; right; right; right; right; right; right
    refine ⟨k,h.row_up p,fun j hj => ?_⟩
    obtain ⟨z,hz,hp,r⟩ := q j hj
    exact ⟨z,hz.trans_le ht,hp,h.row_up r⟩

theorem incL (s t : ℕ) : Included s (s ||| t) :=
  fun j hj => by simp [hj]

theorem incR (s t : ℕ) : Included t (s ||| t) :=
  fun j hj => by simp [hj]

theorem Valid.union (hs : Valid x s) (ht : Valid x t) : Valid x (s ||| t) := by
  intro e i v h
  simp only [row,Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (fun h => rule_up (incL _ _) (hs e i v h))
    (fun h => rule_up (incR _ _) (ht e i v h))

theorem valid_zero (x : Tape) : Valid x 0 := by simp [Valid,row]

theorem record (ht : Valid x t) (r : rule x t e i v) : records x e i v := by
  let m := Nat.pair e (Nat.pair i v)
  refine ⟨t ||| 2^m,?_,by simp [row,m]⟩
  intro d j w h
  simp only [row, Nat.testBit_or, Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
    m,Nat.pair_eq_pair] at h
  rcases h with h | ⟨rfl,rfl,rfl⟩
  · exact rule_up (incL _ _) (ht _ _ _ h)
  exact rule_up (incL _ _) r

theorem union_rows {n : ℕ} (h : ∀ j < n, ∃ z, 0 < z ∧ records x e (Nat.pair i j) z) :
    ∃ t, Valid x t ∧ ∀ j < n, ∃ z, 0 < z ∧ row t e (Nat.pair i j) z := by
  induction n with
  | zero => exact ⟨0,valid_zero _,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    obtain ⟨s,hs,ps⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    obtain ⟨z,hz,t,ht,pt⟩ := h n (Nat.lt_succ_self _)
    refine ⟨_,hs.union ht,fun j hj => ?_⟩
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|hlt
    · exact ⟨z,hz,(incR _ _).row_up pt⟩
    obtain ⟨w,hw,pw⟩ := ps j hlt
    exact ⟨w,hw,(incL _ _).row_up pw⟩

theorem records_exact (x : Tape) (c : Expr) (i v : ℕ) :
    records x (tag c) i v ↔ Evaluates (tapeNat x) c i v := by
  induction c generalizing i v with
  | zero | succ | left | right | oracle =>
    simp only [evaluates_denote,denote,Part.mem_some_iff]
    constructor
    · rintro ⟨t,h,r⟩
      simpa [tag,rule] using h _ _ _ r
    · intro h
      apply record (valid_zero x)
      simp [tag,rule,h]
  | pair a b ha hb =>
    rw [evaluates_pair_iff]
    constructor
    · rintro ⟨t,h,r⟩
      have u := h _ _ _ r
      simp [rule,tag] at u
      exact ⟨_,_,(ha _ _).mp ⟨t,h,u.1⟩,(hb _ _).mp ⟨t,h,u.2⟩,Nat.pair_unpair v⟩
    · rintro ⟨u,w,hu,hw,rfl⟩
      obtain ⟨s,hs,ps⟩ := (ha _ _).mpr hu
      obtain ⟨t,ht,pt⟩ := (hb _ _).mpr hw
      apply record (hs.union ht)
      simpa [rule,tag] using And.intro ((incL s t).row_up ps) ((incR s t).row_up pt)
  | comp a b ha hb =>
    rw [evaluates_comp]
    constructor
    · rintro ⟨t,h,r⟩
      have u := h _ _ _ r
      simp [rule,tag] at u
      obtain ⟨z,_,p,q⟩ := u
      exact ⟨z,(hb _ _).mp ⟨t,h,p⟩,(ha _ _).mp ⟨t,h,q⟩⟩
    · rintro ⟨z,hz,hv⟩
      obtain ⟨s,hs,ps⟩ := (hb _ _).mpr hz
      obtain ⟨t,ht,pt⟩ := (ha _ _).mpr hv
      apply record (hs.union ht)
      simp [rule,tag]
      exact ⟨z,row_bound ((incL s t).row_up ps),(incL s t).row_up ps,(incR s t).row_up pt⟩
  | prim a b ha hb =>
    obtain ⟨⟨k,n⟩,rfl⟩ := Nat.pairEquiv.surjective i
    change records _ _ (Nat.pair k n) _ ↔ Evaluates _ _ (Nat.pair k n) _
    induction n generalizing v with
    | zero =>
      rw [evaluates_prim_zero, ← ha]
      constructor
      · rintro ⟨t,h,r⟩
        have u := h _ _ _ r
        simp [rule,tag] at u
        exact ⟨t,h,u⟩
      · rintro ⟨t,h,r⟩
        apply record h
        simpa [rule,tag] using r
    | succ n ih =>
      rw [evaluates_prim_succ]
      constructor
      · rintro ⟨t,h,r⟩
        have u := h _ _ _ r
        simp [rule,tag] at u
        obtain ⟨z,_,p,q⟩ := u
        exact ⟨z,(ih _).mp ⟨t,h,p⟩,(hb _ _).mp ⟨t,h,q⟩⟩
      · rintro ⟨z,hz,hv⟩
        obtain ⟨s,hs,ps⟩ := (ih _).mpr hz
        obtain ⟨t,ht,pt⟩ := (hb _ _).mpr hv
        apply record (hs.union ht)
        simp [rule,tag]
        exact ⟨z,row_bound ((incL s t).row_up ps),(incL s t).row_up ps,(incR s t).row_up pt⟩
  | mu a ha =>
    rw [evaluates_mu]
    simp_rw [← ha]
    constructor
    · rintro ⟨t,h,r⟩
      have u := h _ _ _ r
      simp [rule,tag] at u
      refine ⟨⟨t,h,u.1⟩,fun j hj => ?_⟩
      obtain ⟨z,_,hz,p⟩ := u.2 j hj
      exact ⟨z,hz,t,h,p⟩
    · rintro ⟨⟨s,hs,ps⟩,p⟩
      obtain ⟨t,ht,pt⟩ := union_rows p
      apply record (hs.union ht)
      simp [rule,tag]
      refine ⟨(incL _ _).row_up ps,fun j hj => ?_⟩
      obtain ⟨z,hz,pz⟩ := pt j hj
      exact ⟨z,row_bound ((incR s t).row_up pz),hz,(incR _ _).row_up pz⟩

end
end InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
