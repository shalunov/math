import IU881ScalarRoot
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

/-- Canonical differences. Exactly one component can carry positive mass,
so the code is a pair of actual model objects, without a quotient. -/
structure SR (M : Model.{u}) where
  pos : NN M
  neg : NN M
  canon : pos = 0 ∨ neg = 0

theorem finite_slack {s t : NN M} (h : s ≤ t) :
    CutAdd M (slackCut M s.v t.v) s.v = t.v := by
  have c := slack_cut s.v t.v
  have l := s.ok
  have r := t.ok
  have y : M.sub (CutAdd M (slackCut M s.v t.v) s.v) t.v := by
    intro x u
    have e := qCode_read (((numerical_cut_spec _).mp (cutAdd_mem c l)).1 _ u)
    rw [← e] at u ⊢
    rcases (cutAdd_has c l _).mp u with v|v|⟨p,q,a,b,z⟩
    · obtain ⟨w,k,j,g⟩ := (slack_mem _ _ _).mp v
      exact j _ (cut_add_increasing k l _ g)
    · exact h _ v
    obtain ⟨w,k,v,g⟩ := (slack_mem _ _ _).mp a
    exact v _ ((cutAdd_has k l _).mpr (.inr (.inr ⟨p,q,g,b,z⟩)))
  apply eqSub y
  by_contra no
  obtain ⟨q,v⟩ := reserve_gap r (cutAdd_mem c l) no
  obtain ⟨_,b⟩ := t.bound
  have g := rationalCut_mem q
  rw [cut_add_assoc c l g,cutAdd_comm l g,← cut_add_assoc c g l] at v
  exact cut_rat_bounded_no_absorption c (subChain (cut_add_increasing c l) (subChain y b)) q
    (fun x a => (slack_mem _ _ _).mpr ⟨_,cutAdd_mem c g,v,a⟩)

def nnDiff (s t : NN M) (h : t ≤ s) : NN M := ⟨_,slack_cut t.v s.v, by
  obtain ⟨q,b⟩ := s.bound
  have z := cut_add_increasing (slack_cut t.v s.v) t.ok
  rw [finite_slack h] at z
  exact ⟨q,subChain z b⟩⟩

def signed (s t : NN M) : SR M :=
  if h : s ≤ t then ⟨0,nnDiff t s h,.inl rfl⟩ else ⟨nnDiff s t (le_of_not_ge h),0,.inr rfl⟩

theorem signed_val (s t : NN M) : (signed s t).pos + t = s + (signed s t).neg := by
  unfold signed
  split
  · rename_i h
    change 0 + t = s + nnDiff t s h
    rw [zero_add,add_comm]
    exact NN.ext (finite_slack h).symm
  rename_i h
  change nnDiff s t (le_of_not_ge h) + t = s + 0
  rw [add_zero]
  exact NN.ext (finite_slack (le_of_not_ge h))

theorem SR.ext {s t : SR M} (h : s.pos+t.neg=t.pos+s.neg) : s = t := by
  rcases s with ⟨a,b,h₁⟩
  rcases t with ⟨c,d,h₂⟩
  change a+d=c+b at h
  have := nn_nonneg a
  have := nn_nonneg b
  have := nn_nonneg c
  have := nn_nonneg d
  have e : a = c ∧ b = d := by grind
  obtain ⟨rfl,rfl⟩ := e
  rfl

def embed (s : NN M) : SR M := ⟨s,0,.inr rfl⟩
instance srZero : Zero (SR M) := ⟨embed 0⟩
instance srOne : One (SR M) := ⟨embed 1⟩
instance srNeg : Neg (SR M) := ⟨fun s => ⟨s.neg,s.pos,s.canon.symm⟩⟩
instance srAdd : Add (SR M) := ⟨fun s t => signed (s.pos+t.pos) (s.neg+t.neg)⟩
instance srMul : Mul (SR M) :=
  ⟨fun s t => signed (s.pos*t.pos+s.neg*t.neg) (s.neg*t.pos+s.pos*t.neg)⟩

theorem sr_add (s t : SR M) :
    (s+t).pos + (s.neg+t.neg) = s.pos+t.pos+(s+t).neg := signed_val _ _

theorem sr_mul (s t : SR M) :
    (s*t).pos + (s.neg*t.pos+s.pos*t.neg) = s.pos*t.pos+s.neg*t.neg+(s*t).neg :=
  signed_val _ _

theorem sr_mul_assoc (s t r : SR M) : (s*t)*r = s*(t*r) := by
  apply SR.ext
  have := sr_mul s t
  have := sr_mul t r
  have := sr_mul (s*t) r
  have := sr_mul s (t*r)
  grind only

theorem sr_distrib (s t r : SR M) : s*(t+r) = s*t+s*r := by
  apply SR.ext
  have := sr_add t r
  have := sr_mul s (t+r)
  have := sr_mul s t
  have := sr_mul s r
  have := sr_add (s*t) (s*r)
  grind only

theorem sr_mul_comm (s t : SR M) : s*t=t*s := by
  apply SR.ext
  have := sr_mul s t
  have := sr_mul t s
  grind only

theorem sr_add_comm (s t : SR M) : s+t=t+s := by
  apply SR.ext
  have := sr_add s t
  have := sr_add t s
  grind only

theorem sr_mul_one (s : SR M) : s*1=s := by
  apply SR.ext
  have := sr_mul s 1
  have a : (1 : SR M).pos = 1 := rfl
  have b : (1 : SR M).neg = 0 := rfl
  grind only

theorem sr_mul_zero (s : SR M) : s*0=0 := by
  apply SR.ext
  have := sr_mul s 0
  have a : (0 : SR M).pos = 0 := rfl
  have b : (0 : SR M).neg = 0 := rfl
  grind only

theorem sr_add_zero (s : SR M) : s+0=s := by
  apply SR.ext
  have := sr_add s 0
  have a : (0 : SR M).pos = 0 := rfl
  have b : (0 : SR M).neg = 0 := rfl
  grind only

instance srRing : CommRing (SR M) where
  add_assoc a b c := by
    apply SR.ext
    have := sr_add a b
    have := sr_add b c
    have := sr_add (a+b) c
    have := sr_add a (b+c)
    grind only
  add_comm := sr_add_comm
  add_zero := sr_add_zero
  zero_add a := (sr_add_comm _ _).trans (sr_add_zero a)
  neg_add_cancel a := by
    apply SR.ext
    have := sr_add (-a) a
    have g : (-a).pos = a.neg := rfl
    have h : (-a).neg = a.pos := rfl
    have p : (0 : SR M).pos = 0 := rfl
    have q : (0 : SR M).neg = 0 := rfl
    grind only
  mul_assoc := sr_mul_assoc
  mul_comm := sr_mul_comm
  mul_zero := sr_mul_zero
  zero_mul a := (sr_mul_comm _ _).trans (sr_mul_zero a)
  mul_one := sr_mul_one
  one_mul a := (sr_mul_comm _ _).trans (sr_mul_one a)
  left_distrib := sr_distrib
  right_distrib a b c := by rw [sr_mul_comm, sr_distrib, sr_mul_comm c a,sr_mul_comm c b]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance srLE : LE (SR M) := ⟨fun s t => s.pos + t.neg ≤ t.pos + s.neg⟩
theorem sr_le (s t : SR M) : s ≤ t ↔ s.pos+t.neg ≤ t.pos+s.neg := Iff.rfl

instance srOrder : LinearOrder (SR M) where
  le_refl _ := le_refl (_ : NN M)
  le_trans a b c h k := by
    rw [sr_le] at h k ⊢
    grind only
  le_antisymm _ _ a b := SR.ext (le_antisymm a b)
  le_total s t := le_total (s.pos+t.neg) _
  toDecidableLE := fun _ _ => propDecidable _

theorem sr_shift (a b c : SR M) : a+c ≤ b+c ↔ a ≤ b := by
  rw [sr_le,sr_le a]
  have := sr_add a c
  have := sr_add b c
  grind only

theorem sr_pos_iff (a : SR M) : 0 < a ↔ a.neg = 0 ∧ 0 < a.pos := by
  rw [lt_iff_le_not_ge,sr_le,sr_le]
  change 0+a.neg ≤ a.pos+0 ∧ ¬ a.pos+0 ≤ 0+a.neg ↔ _
  have := a.canon
  have := nn_nonneg a.neg
  grind only

theorem sr_positive (a b : SR M) (h : 0 < a) (g : 0 < b) : 0 < a*b := by
  rw [sr_pos_iff] at h g
  rw [lt_iff_le_not_ge,sr_le,sr_le]
  change 0+(a*b).neg ≤ (a*b).pos+0 ∧ ¬ (a*b).pos+0 ≤ 0+(a*b).neg
  have t := sr_mul a b
  have : 0 < a.pos*b.pos := by
    have s := nn_strict h.2 g.2
    grind only
  rw [h.1,g.1] at t
  grind only

theorem sr_strict {a b c : SR M} (h : 0 < c) (k : a < b) : c*a < c*b := by
  have v : 0 < b + -a := by
    rw [lt_iff_le_not_ge, ← add_neg_cancel a, sr_shift,sr_shift]
    exact lt_iff_le_not_ge.mp k
  have s := sr_positive _ _ h v
  rw [mul_add,mul_neg,lt_iff_le_not_ge,← add_neg_cancel (c*a),sr_shift,sr_shift] at s
  exact lt_iff_le_not_ge.mpr s

instance srStrict : IsStrictOrderedRing (SR M) where
  add_le_add_left a b h c := (sr_shift a b c).mpr h
  le_of_add_le_add_left a b c h := by
    rw [add_comm a,add_comm a] at h
    exact (sr_shift b c a).mp h
  zero_le_one := ((sr_pos_iff _).mpr ⟨rfl,rat_pos (qOne M)⟩).le
  exists_pair_ne := ⟨0,1,((sr_pos_iff _).mpr ⟨rfl,rat_pos (qOne M)⟩).ne⟩
  mul_lt_mul_of_pos_left _ h _ _ g := sr_strict h g
  mul_lt_mul_of_pos_right _ h a b g := by rw [mul_comm a,mul_comm b]; exact sr_strict h g
end IU881.Freeze.Block.Fourier
