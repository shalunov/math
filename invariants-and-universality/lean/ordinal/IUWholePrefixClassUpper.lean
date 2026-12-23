import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Exact Friedman--Stanley codes for the interval degrees of Chapter 4. -/
universe u
namespace InvariantsUniversality.Chapter4.Interval

open Set Function MeasureTheory MeasurableSpace Order
set_option linter.style.haveILetI false
noncomputable section

structure Code where
  carrier : Type
  space : MeasurableSpace carrier
  rel : carrier → carrier → Prop
  equiv : Equivalence rel
  point : carrier

instance (A : Code) : MeasurableSpace A.carrier := A.space

def Reduction (A B : Code) (f : A.carrier → B.carrier) : Prop :=
  Measurable f ∧ ∀ x y, A.rel x y ↔ B.rel (f x) (f y)

def Reduces (A B : Code) : Prop := ∃ f, Reduction A B f

theorem Reduces.refl (A : Code) : Reduces A A :=
  ⟨id, measurable_id, fun _ _ => Iff.rfl⟩

theorem Reduces.trans {A B C : Code} (h₁ : Reduces A B) (h₂ : Reduces B C) : Reduces A C := by
  obtain ⟨f,hf,h⟩ := h₁
  obtain ⟨g,hg,hh⟩ := h₂
  exact ⟨g ∘ f, hg.comp hf, fun x y => (h x y).trans (hh (f x) (f y))⟩

abbrev Cantor : Code :=
  { carrier := ℕ → Bool
    space := inferInstance
    rel := Eq
    equiv := ⟨Eq.refl, Eq.symm, Eq.trans⟩
    point := fun _ => false }

abbrev Trivial : Code :=
  { carrier := Unit
    space := inferInstance
    rel := fun _ _ => True
    equiv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
    point := () }

theorem trivial_reduces (A : Code) : Reduces Trivial A :=
  ⟨fun _ => A.point, measurable_const, fun _ _ => ⟨fun _ => A.equiv.refl _, fun _ => trivial⟩⟩

def jumpRel (A : Code) (f g : ℕ → A.carrier) : Prop :=
  (∀ n, ∃ m, A.rel (f n) (g m)) ∧ (∀ m, ∃ n, A.rel (f n) (g m))

theorem jumpRel_equiv (A : Code) : Equivalence (jumpRel A) := by
  refine ⟨fun _ => ⟨fun n => ⟨n,A.equiv.refl _⟩, fun n => ⟨n,A.equiv.refl _⟩⟩, ?_, ?_⟩
  · intro x y h
    exact ⟨fun n => ⟨(h.2 n).choose,A.equiv.symm (h.2 n).choose_spec⟩,
      fun n => ⟨(h.1 n).choose,A.equiv.symm (h.1 n).choose_spec⟩⟩
  · intro x y z h k
    constructor
    · intro n
      obtain ⟨m,hm⟩ := h.1 n
      obtain ⟨p,hp⟩ := k.1 m
      exact ⟨p,A.equiv.trans hm hp⟩
    · intro p
      obtain ⟨m,hm⟩ := k.2 p
      obtain ⟨n,hn⟩ := h.2 m
      exact ⟨n,A.equiv.trans hn hm⟩

abbrev Jump (A : Code) : Code :=
  { carrier := ℕ → A.carrier
    space := inferInstance
    rel := jumpRel A
    equiv := jumpRel_equiv A
    point := fun _ => A.point }

abbrev Product (A : ℕ → Code) : Code :=
  { carrier := ∀ n, (A n).carrier
    space := inferInstance
    rel := fun x y => ∀ n, (A n).rel (x n) (y n)
    equiv := ⟨fun x n => (A n).equiv.refl (x n),
      fun h n => (A n).equiv.symm (h n), fun h k n => (A n).equiv.trans (h n) (k n)⟩
    point := fun n => (A n).point }

theorem singleton_reduces (A : Code) : Reduces A (Jump A) := by
  refine ⟨fun x _ => x, measurable_pi_iff.2 fun _ => measurable_id, fun x y => ?_⟩
  exact ⟨fun h => ⟨fun _ => ⟨0,h⟩,fun _ => ⟨0,h⟩⟩, fun j => (j.1 0).choose_spec⟩

theorem jump_reduces {A B : Code} (h : Reduces A B) : Reduces (Jump A) (Jump B) := by
  obtain ⟨f,hf,hh⟩ := h
  refine ⟨fun x n => f (x n), measurable_pi_iff.2 fun n => hf.comp (measurable_pi_apply n), fun x y => ?_⟩
  change jumpRel A x y ↔ jumpRel B (fun n => f (x n)) (fun n => f (y n))
  simp only [jumpRel, ← hh]

theorem factor_reduces_product (A : ℕ → Code) (n : ℕ) : Reduces (A n) (Product A) := by
  classical
  let f (x : (A n).carrier) (m : ℕ) : (A m).carrier :=
    if h : n = m then cast (congrArg (fun k => (A k).carrier) h) x else (A m).point
  have hn (x) : f x n = x := by simp [f]
  have hf₁ : Measurable f := by
    apply measurable_pi_iff.2
    intro m
    by_cases h : m = n
    · subst m
      rw [show (fun x : (A n).carrier => f x n) = id from funext hn]
      exact measurable_id
    · simpa only [f, dite_eq_right (Ne.symm h)] using
        (measurable_const : Measurable (fun _ : (A n).carrier => (A m).point))
  refine ⟨f,hf₁,fun x y => ?_⟩
  change (A n).rel x y ↔ ∀ m, (A m).rel (f x m) (f y m)
  constructor
  · intro h m
    by_cases hm : m = n
    · subst m
      simpa only [hn] using h
    · simpa only [f, dite_eq_right (Ne.symm hm)] using (A m).equiv.refl (A m).point
  · intro h
    simpa only [hn] using h n

/-- Disjoint tags are actual measurable maps on representatives.
The code does not require enumerations of equivalence classes. -/
structure Tags (A : Code) where
  tag : ℕ → A.carrier → A.carrier
  measurable : ∀ n, Measurable (tag n)
  compare : ∀ n m x y, A.rel (tag n x) (tag m y) ↔ n = m ∧ A.rel x y

def Absorbs (A : Code) : Prop := Reduces (Product (fun _ => A)) A

def cantorTag (n : ℕ) (x : Cantor.carrier) (k : ℕ) : Bool :=
  Sum.elim (fun i => decide (i = n)) x (Equiv.natSumNatEquivNat.symm k)

theorem cantorTag_left (n i : ℕ) (x : Cantor.carrier) :
    cantorTag n x (Equiv.natSumNatEquivNat (Sum.inl i)) = decide (i = n) := by
  simp only [cantorTag, Equiv.symm_apply_apply]
  rfl

theorem cantorTag_right (n i : ℕ) (x : Cantor.carrier) :
    cantorTag n x (Equiv.natSumNatEquivNat (Sum.inr i)) = x i := by
  simp [cantorTag]

def cantorTags : Tags Cantor where
  tag := cantorTag
  measurable := by
    intro n
    apply measurable_pi_iff.2
    intro k
    unfold cantorTag
    cases Equiv.natSumNatEquivNat.symm k
    · exact measurable_const
    · exact measurable_pi_apply _
  compare := by
    intro n m x y
    change cantorTag n x = cantorTag m y ↔ n = m ∧ x = y
    constructor
    · intro h
      have hh (k) := congrFun h (Equiv.natSumNatEquivNat (Sum.inl k))
      simp only [cantorTag_left] at hh
      refine ⟨?_, funext fun k => ?_⟩
      · simpa only [decide_true, true_eq_decide_iff] using hh n
      · simpa only [cantorTag_right] using congrFun h (Equiv.natSumNatEquivNat (Sum.inr k))
    · rintro ⟨rfl,rfl⟩
      rfl

def jumpTags (A : Code) (T : Tags A) : Tags (Jump A) where
  tag := fun n x k => T.tag n (x k)
  measurable := fun n => measurable_pi_iff.2 fun k =>
    (T.measurable n).comp (measurable_pi_apply k)
  compare := by
    intro n m x y
    change jumpRel A (fun k => T.tag n (x k)) (fun k => T.tag m (y k)) ↔ _
    simp only [jumpRel, T.compare]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨(h 0).choose_spec.1, fun t => ⟨(h t).choose,(h t).choose_spec.2⟩,
        fun t => ⟨(k t).choose,(k t).choose_spec.2⟩⟩
    · rintro ⟨rfl,h,k⟩
      exact ⟨fun t => ⟨(h t).choose,rfl,(h t).choose_spec⟩,
        fun t => ⟨(k t).choose,rfl,(k t).choose_spec⟩⟩

def productTags (A : ℕ → Code) (T : ∀ n, Tags (A n)) : Tags (Product A) where
  tag := fun n x k => (T k).tag n (x k)
  measurable := fun n => measurable_pi_iff.2 fun k =>
    ((T k).measurable n).comp (measurable_pi_apply k)
  compare := by
    intro n m x y
    change (∀ k, (A k).rel ((T k).tag n (x k)) ((T k).tag m (y k))) ↔
      n = m ∧ ∀ k, (A k).rel (x k) (y k)
    simp only [(T _).compare]
    exact ⟨fun h => ⟨(h 0).1,fun k => (h k).2⟩,fun h k => ⟨h.1,h.2 k⟩⟩

theorem cantorAbsorbs : Absorbs Cantor := by
  let f (x : ℕ → Cantor.carrier) (k : ℕ) :=
    x (Nat.pairEquiv.symm k).1 (Nat.pairEquiv.symm k).2
  refine ⟨f, measurable_pi_iff.2 (fun k =>
    (measurable_pi_apply (Nat.pairEquiv.symm k).2).comp (measurable_pi_apply _)), fun x y => ?_⟩
  change (∀ n, x n = y n) ↔ f x = f y
  constructor
  · intro h
    exact funext fun k => congrFun (h _) _
  · intro h n
    exact funext fun m => by simpa only [f, Equiv.symm_apply_apply] using congrFun h (Nat.pairEquiv (n,m))

theorem jumpAbsorbs (A : Code) (T : Tags A) : Absorbs (Jump A) := by
  let f (x : ℕ → (Jump A).carrier) (k : ℕ) :=
    T.tag (Nat.pairEquiv.symm k).1 (x (Nat.pairEquiv.symm k).1 (Nat.pairEquiv.symm k).2)
  refine ⟨f, measurable_pi_iff.2 (fun k => (T.measurable _).comp
    ((measurable_pi_apply _).comp (measurable_pi_apply _))), fun x y => ?_⟩
  change (∀ n, jumpRel A (x n) (y n)) ↔ jumpRel A (f x) (f y)
  have read (x : ℕ → (Jump A).carrier) (n m : ℕ) :
      f x (Nat.pairEquiv (n,m)) = T.tag n (x n m) := by simp [f]
  constructor
  · intro h
    constructor
    · intro k
      obtain ⟨⟨n,m⟩,rfl⟩ := Nat.pairEquiv.surjective k
      obtain ⟨p,hp⟩ := (h n).1 m
      exact ⟨Nat.pairEquiv (n,p), by rw [read,read,T.compare]; exact ⟨rfl,hp⟩⟩
    · intro k
      obtain ⟨⟨n,m⟩,rfl⟩ := Nat.pairEquiv.surjective k
      obtain ⟨p,hp⟩ := (h n).2 m
      exact ⟨Nat.pairEquiv (n,p), by rw [read,read,T.compare]; exact ⟨rfl,hp⟩⟩
  · intro h n
    constructor
    · intro m
      obtain ⟨k,hk⟩ := h.1 (Nat.pairEquiv (n,m))
      obtain ⟨⟨n',p⟩,rfl⟩ := Nat.pairEquiv.surjective k
      rw [read,read,T.compare] at hk
      exact ⟨p,hk.1.symm ▸ hk.2⟩
    · intro m
      obtain ⟨k,hk⟩ := h.2 (Nat.pairEquiv (n,m))
      obtain ⟨⟨n',p⟩,rfl⟩ := Nat.pairEquiv.surjective k
      rw [read,read,T.compare] at hk
      exact ⟨p,hk.1 ▸ hk.2⟩

theorem productAbsorbs (A : ℕ → Code) (h : ∀ n, Absorbs (A n)) : Absorbs (Product A) := by
  choose f hfm hfr using h
  let g (x : ℕ → (Product A).carrier) (n : ℕ) := f n (fun m => x m n)
  refine ⟨g, measurable_pi_iff.2 (fun n => (hfm n).comp
    (measurable_pi_iff.2 fun m => (measurable_pi_apply n).comp (measurable_pi_apply m))),
    fun x y => ?_⟩
  change (∀ m n, (A n).rel (x m n) (y m n)) ↔
    ∀ n, (A n).rel (f n (fun m => x m n)) (f n (fun m => y m n))
  simp only [← hfr]
  exact ⟨fun h n m => h m n,fun h m n => h n m⟩

/-- The predetermined cofinal sequences in the definition of J at
nonzero limits. A value at an uncountable limit is immaterial here. -/
structure LadderSystem where
  stages : ∀ (a : Ordinal.{u}), IsSuccLimit a → ℕ → Iio a
  increasing : ∀ a ha, StrictMono (stages a ha)
  cofinal : ∀ a ha, Countable (Iio a) → ∀ x < a, ∃ n, x ≤ (stages a ha n).1

def growLadder {a : Ordinal.{u}} (ha : IsSuccLimit a) (e : ℕ → Iio a) : ℕ → Iio a
  | 0 => ⟨Order.succ (e 0).1, ha.succ_lt (e 0).2⟩
  | n+1 => ⟨Order.succ (max (growLadder ha e n).1 (e (n+1)).1),
      ha.succ_lt (max_lt (growLadder ha e n).2 (e (n+1)).2)⟩

theorem growLadder_increasing {a : Ordinal.{u}} (ha : IsSuccLimit a) (e : ℕ → Iio a) :
    StrictMono (growLadder ha e) :=
  strictMono_nat_of_lt_succ fun n => by
    change (growLadder ha e n).1 <
      Order.succ (max (growLadder ha e n).1 (e (n+1)).1)
    exact (le_max_left _ _).trans_lt (Order.lt_succ _)

theorem le_growLadder {a : Ordinal.{u}} (ha : IsSuccLimit a) (e : ℕ → Iio a) (n : ℕ) :
    (e n).1 ≤ (growLadder ha e n).1 := by
  cases n with
  | zero => exact (Order.lt_succ _).le
  | succ n => exact (le_max_right _ _).trans (Order.lt_succ _).le

/-- The strictly increasing cofinal sequence used only at countable
limits exists by growing a countable enumeration. At larger limits,
which no theorem below uses, grow the constant zero sequence. -/
def chooseLadder (a : Ordinal.{u}) (ha : IsSuccLimit a) : ℕ → Iio a := by
  classical
  exact if hc : Countable (Iio a) then
    letI := hc
    haveI : Nonempty (Iio a) := ⟨0,ha.pos⟩
    growLadder ha (exists_surjective_nat (Iio a)).choose
  else growLadder ha (fun _ => ⟨0,ha.pos⟩)

def defaultLadderSystem : LadderSystem.{u} where
  stages := chooseLadder
  increasing := fun a ha => by
    unfold chooseLadder
    split <;> exact growLadder_increasing _ _
  cofinal := by
    intro a ha hc x hx
    letI := hc
    haveI : Nonempty (Iio a) := ⟨0,ha.pos⟩
    obtain ⟨n,hn⟩ := (exists_surjective_nat (Iio a)).choose_spec ⟨x,hx⟩
    refine ⟨n,?_⟩
    rw [chooseLadder, dite_eq_left hc]
    have h := le_growLadder ha (exists_surjective_nat (Iio a)).choose n
    simpa only [hn] using h

def FS (L : LadderSystem.{u}) (a : Ordinal.{u}) : Code :=
  Ordinal.limitRecOn a Cantor (fun _ A => Jump A)
    (fun a ha prev => Product fun n => prev (L.stages a ha n).1 (L.stages a ha n).2)

@[simp] theorem fs_zero (L : LadderSystem.{u}) : FS L 0 = Cantor :=
  Ordinal.limitRecOn_zero _ _ _

@[simp] theorem fs_add_one (L : LadderSystem.{u}) (a : Ordinal.{u}) :
    FS L (a + 1) = Jump (FS L a) :=
  Ordinal.limitRecOn_add_one _ _ _ _

theorem fs_limit (L : LadderSystem.{u}) {a : Ordinal.{u}} (ha : IsSuccLimit a) :
    FS L a = Product fun n => FS L (L.stages a ha n).1 :=
  Ordinal.limitRecOn_limit _ _ _ _ ha

def fsTags (L : LadderSystem.{u}) (a : Ordinal.{u}) : Tags (FS L a) := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    rw [fs_zero]
    exact cantorTags
  | add_one a ih =>
    rw [fs_add_one]
    exact jumpTags _ ih
  | limit a ha ih =>
    rw [fs_limit L ha]
    exact productTags _ fun n => ih (L.stages a ha n).1 (L.stages a ha n).2

theorem fsAbsorbs (L : LadderSystem.{u}) (a : Ordinal.{u}) : Absorbs (FS L a) := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    rw [fs_zero]
    exact cantorAbsorbs
  | add_one a _ =>
    rw [fs_add_one]
    exact jumpAbsorbs _ (fsTags L a)
  | limit a ha ih =>
    rw [fs_limit L ha]
    exact productAbsorbs _ fun n => ih (L.stages a ha n).1 (L.stages a ha n).2

theorem countableOrdinalDown {a b : Ordinal.{u}} (hb : Countable (Iio b)) (h : a ≤ b) :
    Countable (Iio a) := by
  haveI := hb
  let f (x : Iio a) : Iio b := ⟨x.1, x.2.trans_le h⟩
  exact (show Injective f from fun _ _ e => Subtype.ext (congrArg (fun z : Iio b => z.1) e)).countable

/-- The exact jump degree is monotone under increasing the (countable)
height; at a limit use one sufficiently high actual product coordinate. -/
theorem fsMono (L : LadderSystem.{u}) (b : Ordinal.{u}) :
    Countable (Iio b) → ∀ a ≤ b, Reduces (FS L a) (FS L b) := by
  induction b using Ordinal.limitRecOn with
  | zero =>
    intro _ a ha
    have e : a = 0 := ha.antisymm zero_le
    subst a
    exact Reduces.refl _
  | add_one b ih =>
    intro hc a ha
    rcases ha.eq_or_lt with rfl | ha
    · exact Reduces.refl _
    · have ha' : a ≤ b := Order.lt_succ_iff.1 (by rwa [Order.succ_eq_add_one])
      rw [fs_add_one]
      exact (ih (countableOrdinalDown hc le_self_add) a ha').trans (singleton_reduces _)
  | limit b hb ih =>
    intro hc a ha
    rcases ha.eq_or_lt with rfl | ha
    · exact Reduces.refl _
    · obtain ⟨n,hn⟩ := L.cofinal b hb hc a ha
      have hs := (L.stages b hb n).2
      have hr := ih _ hs (countableOrdinalDown hc hs.le) a hn
      rw [fs_limit L hb]
      exact hr.trans (factor_reduces_product (fun k => FS L (L.stages b hb k).1) n)

def BorelRel (A : Code) : Prop :=
  MeasurableSet {p : A.carrier × A.carrier | A.rel p.1 p.2}

theorem jumpBorel {A : Code} (h : BorelRel A) : BorelRel (Jump A) := by
  have hnm (n m : ℕ) :
      MeasurableSet {p : (Jump A).carrier × (Jump A).carrier | A.rel (p.1 n) (p.2 m)} := by
    let f (p : (Jump A).carrier × (Jump A).carrier) : A.carrier × A.carrier := (p.1 n,p.2 m)
    have hf : Measurable f := ((measurable_pi_apply n).comp measurable_fst).prodMk
      ((measurable_pi_apply m).comp measurable_snd)
    exact h.preimage hf
  have hb := (MeasurableSet.iInter fun n => MeasurableSet.iUnion (hnm n)).inter
    (MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n => hnm n m)
  change MeasurableSet {p : (Jump A).carrier × (Jump A).carrier | jumpRel A p.1 p.2}
  convert hb using 1
  ext p
  simp only [jumpRel, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]

theorem productBorel (A : ℕ → Code) (h : ∀ n, BorelRel (A n)) : BorelRel (Product A) := by
  have hn (n : ℕ) :
      MeasurableSet {p : (Product A).carrier × (Product A).carrier | (A n).rel (p.1 n) (p.2 n)} := by
    let f (p : (Product A).carrier × (Product A).carrier) :
      (A n).carrier × (A n).carrier := (p.1 n,p.2 n)
    have hf : Measurable f := ((measurable_pi_apply n).comp measurable_fst).prodMk
      ((measurable_pi_apply n).comp measurable_snd)
    exact (h n).preimage hf
  change MeasurableSet {p : (Product A).carrier × (Product A).carrier |
    ∀ n, (A n).rel (p.1 n) (p.2 n)}
  convert MeasurableSet.iInter hn using 1
  ext p
  simp only [mem_ofPred_eq, mem_iInter]

theorem fsBorel (L : LadderSystem.{u}) (a : Ordinal.{u}) : BorelRel (FS L a) := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    rw [fs_zero]
    exact measurableSet_diagonal
  | add_one a ih =>
    rw [fs_add_one]
    exact jumpBorel ih
  | limit a ha ih =>
    rw [fs_limit L ha]
    exact productBorel _ (fun n => ih _ (L.stages a ha n).2)

def Standard (A : Code) : Prop := StandardBorelSpace A.carrier

theorem productStandard (A : ℕ → Code) (h : ∀ n, Standard (A n)) : Standard (Product A) := by
  letI (n : ℕ) : StandardBorelSpace (A n).carrier := h n
  exact inferInstanceAs (StandardBorelSpace (∀ n, (A n).carrier))

theorem fsStandard (L : LadderSystem.{u}) (a : Ordinal.{u}) : Standard (FS L a) := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    rw [fs_zero]
    exact inferInstanceAs (StandardBorelSpace (ℕ → Bool))
  | add_one a ih =>
    rw [fs_add_one]
    exact productStandard _ (fun _ => ih)
  | limit a ha ih =>
    rw [fs_limit L ha]
    exact productStandard _ (fun n => ih _ (L.stages a ha n).2)

def IntervalCode (L : LadderSystem.{u}) (a : Ordinal.{u}) : Code :=
  if a = 0 then Trivial else FS L a

theorem intervalCodeMono (L : LadderSystem.{u}) {a b : Ordinal.{u}}
    (hc : Countable (Iio b)) (hab : a ≤ b) : Reduces (IntervalCode L a) (IntervalCode L b) := by
  by_cases ha : a = 0
  · simpa only [IntervalCode, ite_eq_left ha] using trivial_reduces (IntervalCode L b)
  · have hb : b ≠ 0 := ne_of_gt ((lt_of_le_of_ne zero_le (Ne.symm ha)).trans_le hab)
    simpa only [IntervalCode, ite_eq_right ha, ite_eq_right hb] using fsMono L b hc a hab

/-- Countable products of explicitly measured reductions. -/
theorem product_reduces (A B : ℕ → Code) (h : ∀ n, Reduces (A n) (B n)) :
    Reduces (Product A) (Product B) := by
  choose f hm hr using h
  refine ⟨fun x n => f n (x n), measurable_pi_iff.2 fun n =>
    (hm n).comp (measurable_pi_apply n), ?_⟩
  intro x y
  change (∀ n, (A n).rel (x n) (y n)) ↔ ∀ n, (B n).rel (f n (x n)) (f n (y n))
  exact ⟨fun h n => (hr n _ _).1 (h n), fun h n => (hr n _ _).2 (h n)⟩

theorem product_into_fs (L : LadderSystem.{u}) (a : Ordinal.{u})
    (hc : Countable (Iio a)) (b : ℕ → Ordinal.{u}) (hb : ∀ n, b n ≤ a) :
    Reduces (Product fun n => FS L (b n)) (FS L a) :=
  (product_reduces _ _ fun n => fsMono L a hc (b n) (hb n)).trans (fsAbsorbs L a)

/-- The open-interval proof works with any standard Borel presentation.
This reading predicate keeps the actual jointly Borel map on raw data. -/
def Reads {Z : Type*} [MeasurableSpace Z] (R : Z → Z → Prop) (A : Code) : Prop :=
  ∃ f : Z → A.carrier, Measurable f ∧ ∀ x y, R x y ↔ A.rel (f x) (f y)

theorem Reads.comp {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    {R : W → W → Prop} {A : Code} (h : Reads R A)
    (f : Z → W) (hf : Measurable f) :
    Reads (fun x y => R (f x) (f y)) A := by
  obtain ⟨g,hg,hc⟩ := h
  exact ⟨g ∘ f,hg.comp hf,fun _ _ => hc _ _⟩

theorem Reads.trans {Z : Type*} [MeasurableSpace Z] {R : Z → Z → Prop} {A B : Code}
    (h : Reads R A) (r : Reduces A B) : Reads R B := by
  obtain ⟨f,hf,hc⟩ := h
  obtain ⟨g,hg,hh⟩ := r
  exact ⟨g ∘ f,hg.comp hf,fun x y => (hc x y).trans (hh (f x) (f y))⟩

theorem Reads.congr {Z : Type*} [MeasurableSpace Z] {R S : Z → Z → Prop} {A : Code}
    (h : Reads R A) (he : ∀ x y, R x y ↔ S x y) : Reads S A := by
  obtain ⟨f,hf,hc⟩ := h
  exact ⟨f,hf,fun x y => (he x y).symm.trans (hc x y)⟩

theorem Reads.borel {Z : Type*} [MeasurableSpace Z] {R : Z → Z → Prop} {A : Code}
    (h : Reads R A) (hB : BorelRel A) : MeasurableSet {p : Z × Z | R p.1 p.2} := by
  obtain ⟨f,hf,hr⟩ := h
  convert hB.preimage ((hf.comp measurable_fst).prodMk (hf.comp measurable_snd)) using 1
  ext p
  exact hr _ _

theorem readsProduct {Z : Type*} [MeasurableSpace Z] (R : ℕ → Z → Z → Prop)
    (A : ℕ → Code) (h : ∀ n, Reads (R n) (A n)) :
    Reads (fun x y => ∀ n, R n x y) (Product A) := by
  choose f hf he using h
  exact ⟨fun x n => f n x, measurable_pi_iff.2 hf,
    fun x y => ⟨fun h n => (he n x y).1 (h n), fun h n => (he n x y).2 (h n)⟩⟩

theorem readsCountableSame {ι Z : Type*} [Countable ι] [MeasurableSpace Z]
    (A : Code) (hA : Absorbs A) (R : ι → Z → Z → Prop) (h : ∀ n, Reads (R n) A) :
    Reads (fun x y => ∀ n, R n x y) A := by
  classical
  by_cases hι : Nonempty ι
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    have hR := (readsProduct (fun n => R (e n)) _ (fun n => h (e n))).trans hA
    exact hR.congr fun _ _ =>
      ⟨fun k i => by obtain ⟨n,rfl⟩ := he i; exact k n, fun k n => k (e n)⟩
  · exact ⟨fun _ => A.point, measurable_const, fun _ _ =>
      ⟨fun _ => A.equiv.refl _, fun _ i => (hι ⟨i⟩).elim⟩⟩

theorem readsPair {Z : Type*} [MeasurableSpace Z] (A : Code) (hA : Absorbs A)
    (R S : Z → Z → Prop) (hr : Reads R A) (hs : Reads S A) :
    Reads (fun x y => R x y ∧ S x y) A := by
  let M : Bool → Z → Z → Prop := fun b => if b then R else S
  have hM (b : Bool) : Reads (M b) A := by
    cases b
    · exact hs
    · exact hr
  exact (readsCountableSame A hA M hM).congr fun _ _ =>
    ⟨fun h => ⟨h true,h false⟩,fun h b => by cases b; exact h.2; exact h.1⟩

/-- A nonempty countable roster compared by both inclusions. -/
def RosterEq {Z : Type*} (R : (Z × ℕ) → (Z × ℕ) → Prop) (x y : Z) : Prop :=
  (∀ n, ∃ m, R (x,n) (y,m)) ∧ (∀ m, ∃ n, R (x,n) (y,m))

theorem readsRoster {Z : Type*} [MeasurableSpace Z] {R : (Z × ℕ) → (Z × ℕ) → Prop}
    {A : Code} (h : Reads R A) : Reads (RosterEq R) (Jump A) := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨fun x n => f (x,n),
    measurable_pi_iff.2 fun n => hf.comp (measurable_id.prodMk measurable_const), ?_⟩
  intro x y
  change RosterEq R x y ↔ jumpRel A (fun n => f (x,n)) (fun n => f (y,n))
  simp only [RosterEq, jumpRel, he]

def RowEq {Z : Type*} (R : (Z × ℕ) → (Z × ℕ) → Prop)
    (p : Z → ℕ → Bool) (x y : Z) : Prop :=
  (∀ n, p x n = true → ∃ m, p y m = true ∧ R (x,n) (y,m)) ∧
  (∀ m, p y m = true → ∃ n, p x n = true ∧ R (x,n) (y,m))

/-- A Borel row may be empty. Its jump readout tags empty separately,
and lists a selected neighbor whenever one exists. -/
theorem readsRow {Z : Type*} [MeasurableSpace Z] {R : (Z × ℕ) → (Z × ℕ) → Prop}
    {A : Code} (T : Tags A) (h : Reads R A)
    (p : Z → ℕ → Bool) (hm : ∀ n, Measurable fun x => p x n) :
    Reads (RowEq R p) (Jump A) := by
  classical
  obtain ⟨f,hf,he⟩ := h
  let good (x : Z) (n : ℕ) := p x n = true
  let nonempty (x : Z) := ∃ n, good x n
  let first (x : Z) := if hn : nonempty x then Nat.find hn else 0
  let read (x : Z) (n : ℕ) :=
    if nonempty x then T.tag 1 (f (x,if good x n then n else first x)) else T.tag 0 A.point
  have hg (n) : MeasurableSet {x | good x n} := (hm n) (MeasurableSet.singleton true)
  have hne : MeasurableSet {x | nonempty x} := by
    rw [show {x | nonempty x} = ⋃ n, {x | good x n} from by ext x; simp [nonempty]]
    exact MeasurableSet.iUnion hg
  have hfirst : Measurable first := by
    apply measurable_to_countable'
    intro k
    have hs : MeasurableSet {x | good x k ∧ ∀ j < k, ¬ good x j} := by
      have hL (n : ℕ) : MeasurableSet {x | n < k → ¬ good x n} := by
        by_cases hn : n < k
        · simp only [hn, true_implies]
          exact (hg n).compl
        · simp only [hn, false_implies, ofPred_true, MeasurableSet.univ]
      convert (hg k).inter (MeasurableSet.iInter hL) using 1
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    have e : first ⁻¹' {k} =
        {x | good x k ∧ ∀ j < k, ¬ good x j} ∪ ({x | nonempty x}ᶜ ∩ {x | 0 = k}) := by
      ext x
      by_cases hx : nonempty x
      · simp [first, hx, Nat.find_eq_iff]
      · have hx' : ¬ good x k := fun hk => hx ⟨k,hk⟩
        simp [first,hx,hx']
    rw [e]
    exact hs.union (hne.compl.inter (by
      by_cases hk : 0 = k <;> simp [hk]))
  have hrdr : Measurable read := by
    apply measurable_pi_iff.2
    intro n
    apply Measurable.piecewise hne ?_ measurable_const
    apply (T.measurable 1).comp (hf.comp (measurable_id.prodMk ?_))
    exact Measurable.piecewise (hg n) measurable_const hfirst
  have hchoose {x} (hx : nonempty x) (n) : good x (if good x n then n else first x) := by
    by_cases hn : good x n
    · simpa only [ite_eq_left hn] using hn
    · simpa only [ite_eq_right hn, first, dite_eq_left hx] using Nat.find_spec hx
  have hgood (x) {n} (hn : good x n) : read x n = T.tag 1 (f (x,n)) := by
    simp only [read, ite_eq_left (show nonempty x from ⟨n,hn⟩), ite_eq_left hn]
  refine ⟨read,hrdr,fun x y => ?_⟩
  change RowEq R p x y ↔ jumpRel A (read x) (read y)
  by_cases hx : nonempty x <;> by_cases hy : nonempty y
  · have hread (x y : Z) (hx : nonempty x) (hy : nonempty y) (n m : ℕ) :
        A.rel (read x n) (read y m) ↔
        R (x,if good x n then n else first x) (y,if good y m then m else first y) := by
      simp only [read, ite_eq_left hx, ite_eq_left hy, T.compare, true_and]
      exact (he _ _).symm
    constructor
    · intro h
      constructor
      · intro n
        obtain ⟨m,hm,hrel⟩ := h.1 _ (hchoose hx n)
        exact ⟨m, (hread x y hx hy n m).2 (by simpa only [ite_eq_left (show good y m from hm)] using hrel)⟩
      · intro m
        obtain ⟨n,hn,hrel⟩ := h.2 _ (hchoose hy m)
        exact ⟨n, (hread x y hx hy n m).2 (by simpa only [ite_eq_left (show good x n from hn)] using hrel)⟩
    · intro h
      constructor
      · intro n hn
        obtain ⟨m,hm⟩ := h.1 n
        exact ⟨_,hchoose hy m,by simpa only [ite_eq_left (show good x n from hn)] using (hread x y hx hy n m).1 hm⟩
      · intro m hm
        obtain ⟨n,hn⟩ := h.2 m
        exact ⟨_,hchoose hx n,by simpa only [ite_eq_left (show good y m from hm)] using (hread x y hx hy n m).1 hn⟩
  · obtain ⟨n,hn⟩ := hx
    constructor
    · intro h
      obtain ⟨m,hm,_⟩ := h.1 n hn
      exact (hy ⟨m,hm⟩).elim
    · intro h
      obtain ⟨m,hm⟩ := h.1 n
      have hmy : read y m = T.tag 0 A.point := ite_eq_right hy
      rw [hgood x hn, hmy, T.compare] at hm
      exact (Nat.one_ne_zero hm.1).elim
  · obtain ⟨m,hm⟩ := hy
    constructor
    · intro h
      obtain ⟨n,hn,_⟩ := h.2 m hm
      exact (hx ⟨n,hn⟩).elim
    · intro h
      obtain ⟨n,hn⟩ := h.2 m
      have hnx : read x n = T.tag 0 A.point := ite_eq_right hx
      rw [hgood y hm, hnx, T.compare] at hn
      exact (Nat.zero_ne_one hn.1).elim
  · constructor
    · intro _
      refine ⟨fun n => ⟨0,?_⟩, fun m => ⟨0,?_⟩⟩ <;>
        simp only [read, ite_eq_right hx, ite_eq_right hy] <;> exact A.equiv.refl _
    · intro _
      exact ⟨fun n hn => (hx ⟨n,hn⟩).elim, fun m hm => (hy ⟨m,hm⟩).elim⟩

abbrev Rank (a : Ordinal.{u}) := Iio a

abbrev Before {a : Ordinal.{u}} (r : Rank a) :=
  {s : Rank a // s.1 < r.1}

structure ParentSpec {a : Ordinal.{u}} (r : Rank a) where
  rank : Before r
  parent : ℕ → ℕ

/-- Local entries in the printed raw diagram. Address roster enumerations
are fixed once. 'none' at depth one omits a comparison with a common
constant marker, which does not affect equality of vertex values. -/
inductive Shape {a : Ordinal.{u}} (r : Rank a) where
  | base (hr : r.1 = 0)
  | successor (p : Before r) (hr : p.1.1 + 1 = r.1) (parent : Option (ParentSpec r))
  | limit (hr : IsSuccLimit r.1) (ladder : ℕ → Before r)
      (prefixIndex : ∀ n, (Fin (n+1) → ℕ) ≃ ℕ)

abbrev Shape.Entry {a : Ordinal.{u}} {r : Rank a} : Shape r → Type
  | .base _ => ℕ → Bool
  | .successor _ _ _ => ℕ → Bool
  | .limit _ _ _ => ℕ → ℕ

instance {a : Ordinal.{u}} {r : Rank a} (s : Shape r) : MeasurableSpace s.Entry := by
  cases s <;> exact inferInstanceAs (MeasurableSpace (ℕ → _))

theorem shapeEntryStandard {a : Ordinal.{u}} {r : Rank a} (s : Shape r) :
    StandardBorelSpace s.Entry := by
  cases s with
  | base => exact inferInstanceAs (StandardBorelSpace (ℕ → Bool))
  | successor => exact inferInstanceAs (StandardBorelSpace (ℕ → Bool))
  | limit => exact inferInstanceAs (StandardBorelSpace (ℕ → ℕ))

def prefixRead (n : ℕ) (e : (Fin (n+1) → ℕ) ≃ ℕ) (x : ℕ → ℕ) : ℕ :=
  e (fun k => x k)

theorem prefixRead_measurable (n) (e : (Fin (n+1) → ℕ) ≃ ℕ) :
    Measurable (prefixRead n e) := by
  have h : Measurable (fun f : Fin (n+1) → ℕ => e f) :=
    measurable_of_countable (fun f : Fin (n+1) → ℕ => e f)
  exact h.comp (measurable_pi_iff.2 fun k => measurable_pi_apply k.1)

structure DiagramSpec (a : Ordinal.{u}) where
  shape : (r : Rank a) → Shape r

abbrev Diagram {a : Ordinal.{u}} (D : DiagramSpec a) := ∀ r : Rank a, ℕ → (D.shape r).Entry

theorem diagramStandard {a : Ordinal.{u}} (D : DiagramSpec a) [Countable (Rank a)] :
    StandardBorelSpace (Diagram D) := by
  haveI (r : Rank a) : StandardBorelSpace (D.shape r).Entry := shapeEntryStandard _
  exact inferInstanceAs (StandardBorelSpace (∀ r : Rank a, ℕ → (D.shape r).Entry))

def neighborEq (R : ℕ → ℕ → Prop) (x y : ℕ → Bool) : Prop :=
  (∀ n, x n = true → ∃ m, y m = true ∧ R n m) ∧
  (∀ m, y m = true → ∃ n, x n = true ∧ R n m)

def parentEq {a : Ordinal.{u}} {r : Rank a}
    (prev : ∀ _q : Before r, ℕ → ℕ → Prop) (parent : Option (ParentSpec r)) (i j : ℕ) : Prop :=
  match parent with
  | none => True
  | some p => prev p.rank (p.parent i) (p.parent j)

def shapeEq {a : Ordinal.{u}} {r : Rank a} (s : Shape r)
    (prev : ∀ _q : Before r, ℕ → ℕ → Prop)
    (x y : s.Entry) (i j : ℕ) : Prop :=
  match s with
  | .base _ => x = y
  | .successor p _ parent => neighborEq (prev p) x y ∧ parentEq prev parent i j
  | .limit _ ladder code => ∀ n, prev (ladder n) (prefixRead n (code n) x) (prefixRead n (code n) y)

private theorem rankWellFounded (a : Ordinal.{u}) :
    WellFounded (fun r s : Rank a => r.1 < s.1) :=
  InvImage.wf Subtype.val wellFounded_lt

def vertexEq {a : Ordinal.{u}} (D : DiagramSpec a) (x y : Diagram D)
    (r : Rank a) : ℕ → ℕ → Prop :=
  (rankWellFounded a).fix (fun r prev i j =>
    shapeEq (D.shape r) (fun q => prev q.1 q.2) (x r i) (y r j) i j) r

theorem vertexEq_unfold {a : Ordinal.{u}} (D : DiagramSpec a) (x y : Diagram D)
    (r : Rank a) (i j : ℕ) :
    vertexEq D x y r i j ↔
      shapeEq (D.shape r) (fun q => vertexEq D x y q.1) (x r i) (y r j) i j := by
  unfold vertexEq
  rw [WellFounded.fix_eq]

def rosterEq {a : Ordinal.{u}} (D : DiagramSpec a) (x y : Diagram D) (r : Rank a) : Prop :=
  (∀ n, ∃ m, vertexEq D x y r n m) ∧ (∀ m, ∃ n, vertexEq D x y r n m)

def Prefix {a : Ordinal.{u}} (D : DiagramSpec a) (b : Ordinal.{u}) (x y : Diagram D) : Prop :=
  ∀ r : Rank a, r.1 < b → rosterEq D x y r

/-- The input is the entire literal prefix class, not a single raw
representative. Repetitions in rosters are not excluded. -/
abbrev PrefixClass {a : Ordinal.{u}} (D : DiagramSpec a) (b : Ordinal.{u}) (x₀ : Diagram D) :=
  {x : Diagram D // Prefix D b x x₀}

def NatReads {Z : Type*} [MeasurableSpace Z] (R : Z → Z → Prop) : Prop :=
  ∃ f : Z → ℕ, Measurable f ∧ ∀ x y, R x y ↔ f x = f y

theorem natReadsCantor {Z : Type*} [MeasurableSpace Z] {R : Z → Z → Prop}
    (h : NatReads R) : Reads R Cantor := by
  obtain ⟨f,hf,he⟩ := h
  let pick (n : ℕ) : Cantor.carrier := cantorTags.tag n Cantor.point
  have hp : Measurable pick := measurable_of_countable pick
  refine ⟨pick ∘ f,hp.comp hf,fun x y => ?_⟩
  change R x y ↔ (cantorTags.tag (f x) Cantor.point = cantorTags.tag (f y) Cantor.point)
  rw [he]
  exact ⟨fun h => congrArg pick h, fun h => ((cantorTags.compare _ _ _ _).1 h).1⟩

theorem readsRowOfNat {Z : Type*} [MeasurableSpace Z]
    {R : (Z × ℕ) → (Z × ℕ) → Prop} (h : NatReads R)
    (p : Z → ℕ → Bool) (hm : ∀ n, Measurable fun x => p x n) :
    Reads (RowEq R p) Cantor := by
  classical
  obtain ⟨f,hf,he⟩ := h
  let members (x : Z) (k : ℕ) := ∃ n, p x n = true ∧ f (x,n) = k
  let read (x : Z) (k : ℕ) : Bool := decide (members x k)
  have hmem (k) : MeasurableSet {x | members x k} := by
    let A (n : ℕ) : Set Z := {x | p x n = true} ∩ {x | f (x,n) = k}
    have hA (n : ℕ) : MeasurableSet (A n) :=
      (hm n (MeasurableSet.singleton _)).inter
        ((hf.comp (measurable_id.prodMk measurable_const)) (MeasurableSet.singleton _))
    convert MeasurableSet.iUnion hA using 1
    ext x
    simp only [mem_ofPred_eq, members, mem_iUnion, A, mem_inter_iff]
  have hr : Measurable read := by
    apply measurable_pi_iff.2
    intro k
    have e : (fun x => read x k) = Set.piecewise {x | members x k} (fun _ => true) (fun _ => false) := by
      funext x
      by_cases h : members x k <;> simp [read, Set.piecewise, h]
    rw [e]
    exact Measurable.piecewise (hmem k) measurable_const measurable_const
  have hchar (x) (y) : read x = read y ↔ ∀ k, members x k ↔ members y k := by
    constructor
    · intro h k
      have hk := congrFun h k
      exact ⟨fun hx => by simpa [read, hx] using hk.symm,
        fun hy => by simpa [read, hy] using hk⟩
    · intro h
      exact funext fun k => by
        by_cases hx : members x k
        · simp [read, hx, (h k).1 hx]
        · simp [read, hx, mt (h k).2 hx]
  refine ⟨read,hr,fun x y => ?_⟩
  change RowEq R p x y ↔ read x = read y
  rw [hchar]
  constructor
  · intro h k
    constructor
    · rintro ⟨n,hn,heq⟩
      obtain ⟨m,hm,hr⟩ := h.1 n hn
      exact ⟨m,hm,((he _ _).1 hr).symm.trans heq⟩
    · rintro ⟨m,hm,heq⟩
      obtain ⟨n,hn,hr⟩ := h.2 m hm
      exact ⟨n,hn,((he _ _).1 hr).trans heq⟩
  · intro h
    constructor
    · intro n hn
      obtain ⟨m,hm,hr⟩ := (h (f (x,n))).1 ⟨n,hn,rfl⟩
      exact ⟨m,hm,(he _ _).2 hr.symm⟩
    · intro m hm
      obtain ⟨n,hn,hr⟩ := (h (f (y,m))).2 ⟨m,hm,rfl⟩
      exact ⟨n,hn,(he _ _).2 hr⟩

theorem dictionaryRead {Z : Type*} [MeasurableSpace Z] {A : Code}
    (f : Z → A.carrier) (hf : Measurable f) (hB : BorelRel A)
    (d : ℕ → A.carrier) (hd : ∀ x, ∃ n, A.rel (f x) (d n)) :
    NatReads (fun x y => A.rel (f x) (f y)) := by
  classical
  let read (x : Z) := Nat.find (hd x)
  have htest (n) : MeasurableSet {x | A.rel (f x) (d n)} :=
    hB.preimage (hf.prodMk measurable_const)
  have hr : Measurable read := by
    apply measurable_to_countable'
    intro k
    have hL (n : ℕ) : MeasurableSet {x | n < k → ¬ A.rel (f x) (d n)} := by
      by_cases hn : n < k
      · simp only [hn,true_implies]
        exact (htest n).compl
      · simp [hn]
    convert (htest k).inter (MeasurableSet.iInter hL) using 1
    ext x
    simp only [mem_preimage, mem_singleton_iff, read, Nat.find_eq_iff, mem_inter_iff,
      mem_ofPred_eq, mem_iInter]
  have hread (x) : A.rel (f x) (d (read x)) := Nat.find_spec (hd x)
  refine ⟨read,hr,fun x y => ?_⟩
  constructor
  · intro h
    have hn (k) : A.rel (f x) (d k) ↔ A.rel (f y) (d k) :=
      ⟨fun h' => A.equiv.trans (A.equiv.symm h) h', fun h' => A.equiv.trans h h'⟩
    have k := (Nat.find_eq_iff _).1 (show Nat.find (hd y) = read y from rfl)
    exact (Nat.find_eq_iff _).2 ⟨(hn _).2 k.1,fun j hj => mt (hn j).1 (k.2 j hj)⟩
  · intro e
    exact A.equiv.trans (hread x) (A.equiv.symm (e.symm ▸ hread y))

theorem NatReads.comp {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    {R : W → W → Prop} (h : NatReads R) (f : Z → W) (hf : Measurable f) :
    NatReads (fun x y => R (f x) (f y)) := by
  obtain ⟨d,hd,he⟩ := h
  exact ⟨d ∘ f,hd.comp hf,fun _ _ => he _ _⟩

def LocalEq {a : Ordinal.{u}} {r : Rank a} {Z W : Type*}
    (s : Shape r) (R : Before r → (W × ℕ) → (W × ℕ) → Prop)
    (raw : Z → W) (idx : Z → ℕ) (entry : Z → s.Entry) (x y : Z) : Prop :=
  shapeEq s (fun p i j => R p (raw x,i) (raw y,j)) (entry x) (entry y) (idx x) (idx y)

theorem readsLocalUpper {a γ : Ordinal.{u}} {r : Rank a} {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (hγ : γ ≤ r.1)
    (s : Shape r) (R : Before r → (W × ℕ) → (W × ℕ) → Prop)
    (old : ∀ p, p.1.1 < γ → NatReads (R p))
    (new : ∀ p, γ ≤ p.1.1 → Reads (R p) (FS L (p.1.1 - γ)))
    (raw : Z → W) (hm : Measurable raw) (idx : Z → ℕ) (hi : Measurable idx)
    (entry : Z → s.Entry) (he : Measurable entry) :
    Reads (LocalEq s R raw idx entry) (FS L (r.1 - γ)) := by
  have hcR : Countable (Iio (r.1 - γ)) := countableOrdinalDown hc
    ((Ordinal.sub_le_self _ _).trans r.2.le)
  have absorb := fsAbsorbs L (r.1 - γ)
  have readPrior (p : Before r) : Reads (R p) (FS L (r.1 - γ)) := by
    rcases lt_or_ge p.1.1 γ with hlt | hge
    · have h := natReadsCantor (old p hlt)
      rw [← fs_zero L] at h
      exact h.trans (fsMono L _ hcR 0 zero_le)
    · have ht : p.1.1 - γ ≤ r.1 - γ :=
        Ordinal.sub_le.2 (p.2.le.trans (Ordinal.le_add_sub r.1 γ))
      exact (new p hge).trans (fsMono L _ hcR _ ht)
  have readParent (p : Option (ParentSpec r)) :
      Reads (fun x y => parentEq (fun q i j => R q (raw x,i) (raw y,j)) p (idx x) (idx y))
        (FS L (r.1 - γ)) := by
    cases p with
    | none =>
      exact ⟨fun _ => (FS L (r.1-γ)).point, measurable_const,
        fun _ _ => ⟨fun _ => (FS L (r.1-γ)).equiv.refl _, fun _ => trivial⟩⟩
    | some p =>
      exact (readPrior p.rank).comp (fun x => (raw x, p.parent (idx x)))
        (hm.prodMk ((measurable_of_countable p.parent).comp hi))
  cases s with
  | base hzero =>
    have hγ' : γ = 0 := (hγ.trans_eq hzero).antisymm zero_le
    have e : r.1 - γ = 0 := by rw [hzero,hγ',Ordinal.sub_self]
    rw [e,fs_zero]
    exact ⟨entry,he,fun _ _ => Iff.rfl⟩
  | successor p hsucc parent =>
    let K (u v : Z × ℕ) := R p (raw u.1,u.2) (raw v.1,v.2)
    have fmeas : Measurable (fun u : Z × ℕ => (raw u.1,u.2)) :=
      (hm.comp measurable_fst).prodMk measurable_snd
    have hpMeas (n) : Measurable (fun x => entry x n) :=
      (measurable_pi_apply n).comp he
    have rowRead : Reads (RowEq K entry) (FS L (r.1 - γ)) := by
      rcases lt_or_ge p.1.1 γ with hlt | hge
      · have hγr : γ = r.1 :=
          hγ.antisymm (hsucc.symm ▸ (by simpa only [Order.succ_eq_add_one] using Order.succ_le_of_lt hlt))
        have e : r.1 - γ = 0 := by rw [hγr, Ordinal.sub_self]
        rw [e,fs_zero]
        exact readsRowOfNat ((old p hlt).comp (fun u => (raw u.1,u.2)) fmeas) entry hpMeas
      · have e : r.1 - γ = (p.1.1 - γ) + 1 := by
          apply Ordinal.sub_eq_of_add_eq
          rw [← add_assoc,Ordinal.add_sub_cancel_of_le hge,hsucc]
        rw [e,fs_add_one]
        exact readsRow (fsTags L _) ((new p hge).comp (fun u => (raw u.1,u.2)) fmeas) entry hpMeas
    exact readsPair _ absorb (RowEq K entry) _ rowRead (readParent parent)
  | limit hlim ladder code =>
    have hR (n : ℕ) : Reads (fun x y => R (ladder n)
        (raw x,prefixRead n (code n) (entry x))
        (raw y,prefixRead n (code n) (entry y))) (FS L (r.1 - γ)) :=
      (readPrior (ladder n)).comp (fun x => (raw x,prefixRead n (code n) (entry x)))
        (hm.prodMk ((prefixRead_measurable n (code n)).comp he))
    exact readsCountableSame _ absorb _ hR

def VertexComparison {a : Ordinal.{u}} (D : DiagramSpec a)
    {Z : Type*} (raw : Z → Diagram D) (r : Rank a) (u v : Z × ℕ) : Prop :=
  vertexEq D (raw u.1) (raw v.1) r u.2 v.2

theorem readsRelativeVertices {a γ : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (D : DiagramSpec a) {Z : Type*} [MeasurableSpace Z]
    (raw : Z → Diagram D) (hm : Measurable raw)
    (hOld : ∀ r : Rank a, r.1 < γ → NatReads (VertexComparison D raw r)) :
    ∀ (r : Rank a), γ ≤ r.1 →
      Reads (VertexComparison D raw r) (FS L (r.1 - γ)) := by
  intro r
  induction r using (rankWellFounded a).induction with
  | h r ih =>
    intro hr
    let entry (x : Z × ℕ) := raw x.1 r x.2
    have he : Measurable entry := by
      apply measurable_from_prod_countable_left
      intro n
      exact (measurable_pi_apply n).comp ((measurable_pi_apply r).comp hm)
    have hLocal := readsLocalUpper L hc hr (D.shape r)
      (fun q => VertexComparison D raw q.1)
      (fun p hp => hOld _ hp) (fun p hp => ih p.1 p.2 hp)
      Prod.fst measurable_fst Prod.snd measurable_snd entry he
    exact hLocal.congr (fun ⟨x,n⟩ ⟨y,m⟩ => (vertexEq_unfold D (raw x) (raw y) r n m).symm)

theorem readsFullVertex {a : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (D : DiagramSpec a) (r : Rank a) :
    Reads (VertexComparison D id r) (FS L r.1) := by
  have h := readsRelativeVertices (γ := 0) L hc D id measurable_id
    (fun _ h => (not_lt_zero h).elim) r zero_le
  simpa only [Ordinal.sub_zero] using h

theorem Reads.equivalence {Z : Type*} [MeasurableSpace Z] {R : Z → Z → Prop} {A : Code}
    (h : Reads R A) : Equivalence R := by
  obtain ⟨f,_,h⟩ := h
  exact ⟨fun x => (h _ _).2 (A.equiv.refl _),
    fun k => (h _ _).2 (A.equiv.symm ((h _ _).1 k)),
    fun k k' => (h _ _).2 (A.equiv.trans ((h _ _).1 k) ((h _ _).1 k'))⟩

theorem readsFullRoster {a : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (D : DiagramSpec a) (r : Rank a) :
    Reads (fun x y => rosterEq D x y r) (FS L (r.1 + 1)) := by
  rw [fs_add_one]
  exact readsRoster (readsFullVertex L hc D r)

theorem prefixEquivalence {a : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (D : DiagramSpec a) (b : Ordinal.{u}) :
    Equivalence (Prefix D b) :=
  ⟨fun x r _ => (readsFullRoster L hc D r).equivalence.refl x,
    fun h r hr => (readsFullRoster L hc D r).equivalence.symm (h r hr),
    fun h h' r hr => (readsFullRoster L hc D r).equivalence.trans (h r hr) (h' r hr)⟩

theorem prefixBorel {a : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (D : DiagramSpec a) (b : Ordinal.{u}) :
    MeasurableSet {p : Diagram D × Diagram D | Prefix D b p.1 p.2} := by
  haveI := hc
  have h (r : Rank a) :
      MeasurableSet {p : Diagram D × Diagram D | r.1 < b → rosterEq D p.1 p.2 r} := by
    by_cases hr : r.1 < b
    · simpa only [hr,true_implies] using (readsFullRoster L hc D r).borel (fsBorel L _)
    · simp [hr]
  convert MeasurableSet.iInter h using 1
  ext p
  simp only [mem_ofPred_eq, mem_iInter, Prefix]

theorem readsOldDictionary {a γ : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (D : DiagramSpec a) (x₀ : Diagram D)
    (r : Rank a) (hr : r.1 < γ) :
    NatReads (VertexComparison D (Subtype.val : PrefixClass D γ x₀ → Diagram D) r) := by
  obtain ⟨f,hf,he⟩ := readsFullVertex L hc D r
  let t (q : PrefixClass D γ x₀ × ℕ) := (q.1.1,q.2)
  have ht : Measurable t := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have h (q : PrefixClass D γ x₀ × ℕ) : ∃ n, (FS L r.1).rel (f (t q)) (f (x₀,n)) := by
    obtain ⟨n,hn⟩ := (q.1.2 r hr).1 q.2
    exact ⟨n,(he _ _).1 hn⟩
  obtain ⟨g,hg,hg'⟩ := dictionaryRead (f ∘ t) (hf.comp ht) (fsBorel L _) (fun n => f (x₀,n)) h
  exact ⟨g,hg,fun u v => (he (t u) (t v)).trans (hg' u v)⟩

/-- The old-value dictionaries use one representative of the whole
prefix class. New vertex values are read at their relative height. -/
theorem readsClassVertex {a γ : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (D : DiagramSpec a) (x₀ : Diagram D)
    (r : Rank a) (hr : γ ≤ r.1) :
    Reads (VertexComparison D (Subtype.val : PrefixClass D γ x₀ → Diagram D) r)
      (FS L (r.1 - γ)) :=
  readsRelativeVertices L hc D Subtype.val measurable_subtype_coe
    (readsOldDictionary L hc D x₀) r hr

theorem readsClassRoster {a γ : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (D : DiagramSpec a) (x₀ : Diagram D)
    (r : Rank a) (hr : γ ≤ r.1) :
    Reads (fun (x y : PrefixClass D γ x₀) => rosterEq D x.1 y.1 r) (FS L ((r.1 - γ) + 1)) := by
  rw [fs_add_one]
  exact readsRoster (readsClassVertex L hc D x₀ r hr)

theorem prefixClass_tail {a γ θ : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (D : DiagramSpec a) (x₀ : Diagram D)
    (x y : PrefixClass D γ x₀) :
    Prefix D θ x.1 y.1 ↔
      ∀ r : {r : Rank a // γ ≤ r.1 ∧ r.1 < θ}, rosterEq D x.1 y.1 r.1 := by
  constructor
  · intro h r
    exact h r.1 r.2.2
  · intro h r hr
    rcases lt_or_ge r.1 γ with hl | hl
    · let eq := (readsFullRoster L hc D r).equivalence
      exact eq.trans (x.2 r hl) (eq.symm (y.2 r hl))
    · exact h ⟨r,hl,hr⟩

theorem ordinalIntervalSuccLe {γ r θ : Ordinal.{u}} (hγ : γ ≤ r)
    (hr : r < θ) : r - γ + 1 ≤ θ - γ := by
  apply Order.succ_le_of_lt
  exact (Ordinal.sub_lt_of_le hγ).2 (hr.trans_eq (Ordinal.add_sub_cancel_of_le (hγ.trans hr.le)).symm)

/-- Chapter 4 Theorem 4.2.2, whole-class upper half, on the printed raw
diagrams. There is no injectivity assumption on earlier rosters or paths.
This also covers reverse cuts, where the interval degree is trivial. -/
theorem wholePrefixClassUpper {a : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (D : DiagramSpec a) (γ θ : Ordinal.{u})
    (hθ : θ ≤ a) (x₀ : Diagram D) :
    Reads (fun (x y : PrefixClass D γ x₀) => Prefix D θ x.1 y.1)
      (IntervalCode L (θ - γ)) := by
  by_cases h : θ ≤ γ
  · have hz := Ordinal.sub_eq_zero_iff_le.2 h
    rw [hz]
    refine ⟨fun _ => (IntervalCode L 0).point,measurable_const, fun x y => ?_⟩
    have hxy := (prefixEquivalence L hc D γ).trans x.2
      ((prefixEquivalence L hc D γ).symm y.2)
    exact ⟨fun _ => (IntervalCode L 0).equiv.refl _,
      fun _ r hr => hxy r (hr.trans_le h)⟩
  · have hn : θ - γ ≠ 0 := Ordinal.sub_ne_zero_iff_lt.2 (lt_of_not_ge h)
    rw [IntervalCode, ite_eq_right hn]
    haveI := hc
    let Earlier := {r : Rank a // γ ≤ r.1 ∧ r.1 < θ}
    have hrel (r : Earlier) :
        Reads (fun (x y : PrefixClass D γ x₀) => rosterEq D x.1 y.1 r.1)
          (FS L (θ - γ)) :=
      (readsClassRoster L hc D x₀ r.1 r.2.1).trans
        (fsMono L _ (countableOrdinalDown hc ((Ordinal.sub_le_self _ _).trans hθ)) _
          (ordinalIntervalSuccLe r.2.1 r.2.2))
    exact (readsCountableSame _ (fsAbsorbs L _) _ hrel).congr
      (fun x y => (prefixClass_tail L hc D x₀ x y).symm)

end
end InvariantsUniversality.Chapter4.Interval
