module

public import Avoid

/-!
An edge has a group displacement and an integer height. In addition to ordinary
edges we allow a jump made of k letters with net gain one. Intermediate points
of a jump need not belong to the domain. This stronger test simplifies the two
first-visit arguments. A profile records positions at successive heights.
-/
@[expose] public section
noncomputable section
namespace Weiss.Ordered

open Classical Set Multiplicative
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]

abbrev Alphabet (G : Type*) := Set (G × Multiplicative ℤ)

variable {D : Alphabet G} {A B : Set X} {x y : X} {e z w : ℤ} {g h : G}
    {k l m n b q : ℕ}

def Word (D : Alphabet G) (l : ℕ) (e : ℤ) (g : G) :=
  (g,ofAdd e) ∈ D^l

theorem Word.mul (a : Word D k z g) (d : Word D l w h) : Word D (k+l) (z+w) (g*h) := by
  rw [Word,pow_add]
  exact mul_mem_mul a d

theorem Word.one (D : Alphabet G) : Word D 0 0 1 := by
  rw [Word,pow_zero]
  exact mem_one.mpr rfl

theorem Word.inv (a : Word D k z g) (t : Test D) : Word D k (-z) g⁻¹ :=
  (t.pow k).inv a

theorem Word.longer (a : Word D k z g) (t : Test D) (u : k ≤ l) : Word D l z g :=
  pow_subset_pow_right t.one u a

theorem Word.pos (a : Word D k z g) (ne : z ≠ 0) : 0 < k := by
  by_contra! n
  have v : k = 0 := by omega
  rw [Word,v,pow_zero] at a
  exact ne (congrArg (fun p => (Prod.snd p).toAdd) (mem_one.mp a))

def Arc (D : Alphabet G) (e : ℤ) (x y : X) :=
  ∃ g, Word D 1 e g ∧ g • x = y

theorem Arc.rev (a : Arc D e x y) (t : Test D) : Arc D (-e) y x := by
  obtain ⟨g,v,rfl⟩ := a
  exact ⟨_,v.inv t,inv_smul_smul g x⟩

def Fast (D : Alphabet G) (e : ℤ) (A : Set X) : ℕ → ℕ → X → Prop
  | 0, _, x => x ∈ A
  | n+1, b, x => x ∈ A ∧ ∃ k ≤ b+2, ∃ g, Word D k e g ∧ Fast D e A n (b+2-k) (g • x)

theorem Fast.start (h : Fast D e A n b x) : x ∈ A := by
  cases n with
  | zero => exact h
  | succ => exact h.1

theorem Fast.restrict (h : Fast D e A n b x) (sub : A ⊆ B) (mb : m ≤ n) (le : b ≤ l) :
    Fast D e B m l x := by
  induction m generalizing n b l x with
  | zero => exact sub h.start
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a,k,u,g,w,v⟩ := h
      exact ⟨sub a,k,by omega,g,w,ih v (by omega) (by omega)⟩

def shifts (p : ℕ → G) (g : G) : ℕ → G := fun i => p i * g

theorem shifts_one (p : ℕ → G) : shifts p 1 = p := funext fun _ => mul_one _

def prepend (p : ℕ → G) : ℕ → G
  | 0 => 1
  | i+1 => p i

def profiles (D : Alphabet G) : ℕ → Set (ℕ → G)
  | 0 => {fun _ => 1}
  | L+1 =>
    prepend '' profiles D L ∪
    (fun p => shifts p.1 p.2.1) '' ((profiles D L) ×ˢ D)

theorem profiles_count (t : Test D) (l : ℕ) :
    (profiles D l).Finite ∧ (profiles D l).ncard ≤ (D.ncard+1)^l := by
  induction l with
  | zero => simp [profiles]
  | succ l ih =>
    rw [profiles]
    have u := ih.1.prod t.fin
    refine ⟨(ih.1.image _).union (u.image _),?_⟩
    refine (ncard_union_le _ _).trans ((Nat.add_le_add (ncard_image_le ih.1)
      (ncard_image_le u)).trans ?_)
    rw [ncard_prod,pow_succ, Nat.mul_add,mul_one,Nat.add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ih.2) ih.2

theorem profiles_shift {p : ℕ → G} (h : p ∈ profiles D l) (w : Word D k e g) :
    shifts p g ∈ profiles D (l+k) := by
  induction k generalizing g e with
  | zero =>
    rw [Word,pow_zero] at w
    have eg := congrArg Prod.fst (mem_one.mp w)
    change g = 1 at eg
    rwa [eg,shifts_one,Nat.add_zero]
  | succ k ih =>
    rw [Word,pow_succ] at w
    obtain ⟨⟨a,i⟩,ha,⟨b,j⟩,hb,r⟩ := mem_mul.mp w
    have eg : a*b = g := congrArg Prod.fst r
    have y := ih (show Word D k i.toAdd a from ha)
    rw [← eg, ← Nat.add_assoc,profiles]
    exact .inr ⟨(shifts p a,(b,j)),⟨y,hb⟩,funext fun _ => mul_assoc _ _ _⟩

/-- A factor of three per height pays for two letters and one recorded
position. A profile contains the initial position at index zero. -/
theorem Fast.profile (t : Test D) (h : Fast D e A n b x) :
    ∃ p ∈ profiles D (b+3*n), ∀ i ≤ n, Word D (b+2*i) (i*e) (p i) ∧ p i • x ∈ A := by
  induction n generalizing b x with
  | zero =>
    refine ⟨fun _ => 1,?_,fun i hi => ?_⟩
    · have u := profiles_shift (l := 0) (p := fun _ => 1)
        (by simp [profiles]) ((Word.one D).longer t (Nat.zero_le b))
      simpa only [shifts_one, Nat.zero_add, Nat.mul_zero,Nat.add_zero] using u
    have : i = 0 := by omega
    rw [this,Nat.cast_zero,zero_mul,one_smul]
    exact ⟨(Word.one D).longer t (Nat.zero_le _),h.start⟩
  | succ n ih =>
    obtain ⟨a,k,u,g,w,v⟩ := h
    obtain ⟨p,hp,r⟩ := ih v
    refine ⟨prepend (shifts p g),?_,?_⟩
    · rw [show b + 3*(n+1) = (b+2-k+3*n+k)+1 by omega,profiles]
      exact .inl (mem_image_of_mem _ (profiles_shift hp w))
    rintro (_|i) hi
    · simp only [prepend, Nat.cast_zero,zero_mul,one_smul]
      exact ⟨(Word.one D).longer t (by omega),a⟩
    obtain ⟨y,z⟩ := r i (by omega)
    have eq : ((i+1 : ℕ) : ℤ)*e = i*e+e := by rw [Nat.cast_succ,add_mul,one_mul]
    simp only [prepend,shifts,eq,mul_smul]
    exact ⟨(y.mul w).longer t (by omega),z⟩

/-- Number of marks n, total length l, and initial point x.
No constraint on the partial sums in this definition. -/
def Travel (D : Alphabet G) (e : ℤ) (A : Set X) : ℕ → ℕ → X → Prop
  | 0, l, x => x ∈ A ∧ l = 0
  | n+1, l, x => x ∈ A ∧ ∃ k ≤ l, ∃ g, Word D k e g ∧ Travel D e A n (l-k) (g • x)

theorem Travel.start (a : Travel D e A n l x) : x ∈ A := by
  cases n <;> exact a.1

theorem Travel.length (a : Travel D e A n l x) (ne : e ≠ 0) : n ≤ l := by
  induction n generalizing l x with
  | zero => omega
  | succ n ih =>
    obtain ⟨_,k,h,_,w,u⟩ := a
    have := ih u
    have := w.pos ne
    omega

def Low (D : Alphabet G) (e : ℤ) (A : Set X) (q : ℕ) :=
  {x | x ∈ A ∧ ¬ Fast D e A q 0 x}

theorem Travel.speed (ne : e ≠ 0) (a : Travel D e (Low D e A q) n l x)
    (large : q + l ≤ b + 2*n) : Fast D e A (min n q) b x := by
  induction n generalizing b l x with
  | zero => exact a.start.1
  | succ n ih =>
    obtain ⟨hx,k,h,g,w,u⟩ := a
    have le : k ≤ b+2 := by
      by_contra! m
      have := u.length ne
      have s := ih u (b := 0) (by omega)
      rw [min_eq_right (show q ≤ n by omega)] at s
      exact u.start.2 s
    by_cases v : q = 0
    · rw [v,min_eq_right (by omega)]
      exact hx.1
    have z := ih u (b := b+2-k) (by omega)
    rw [show min (n+1) q = min n (q-1) + 1 by omega]
    exact ⟨hx.1,k,le,g,w,z.restrict Subset.rfl (by omega) le_rfl⟩

def Score (D : Alphabet G) (e : ℤ) (A : Set X) (i : ℕ) (x : X) :=
  ∃ n l, Travel D e A n l x ∧ i+l ≤ 2*n

theorem Score.base (hx : x ∈ A) : Score D e A 0 x :=
  ⟨0,0,⟨hx,rfl⟩,le_rfl⟩

theorem Score.bound (h : Score D e (Low D e A q) b x) (ne : e ≠ 0) : b < q := by
  obtain ⟨n,l,a,r⟩ := h
  by_contra! t
  have := a.length ne
  have v := a.speed ne (b := 0) (by omega)
  rw [min_eq_right (show q ≤ n by omega)] at v
  exact a.start.2 v

theorem Score.up (h : Score D e A b y) (a : Arc D e x y) (hx : x ∈ A) :
    Score D e A (b+1) x := by
  obtain ⟨n,l,w,r⟩ := h
  obtain ⟨g,z,rfl⟩ := a
  exact ⟨n+1,l+1,⟨hx,1,by omega,g,z,by simpa using w⟩,by omega⟩

theorem Score.down (h : Score D e A b x) (t : Test D) (a : Arc D e x y) (hy : y ∈ A) :
    Score D e A (b-3) y := by
  obtain ⟨n,l,w,r⟩ := h
  by_cases m : b ≤ 3
  · rw [Nat.sub_eq_zero_of_le m]
    exact .base hy
  obtain _|_|n := n
  · omega
  · omega
  obtain ⟨_,i,ile,f,rf,w'⟩ := w
  obtain ⟨_,j,jle,g,rg,z⟩ := w'
  obtain ⟨u,p,rfl⟩ := a
  have s := rg.mul (rf.mul (p.inv t))
  rw [add_neg_cancel,add_zero] at s
  refine ⟨n+1,l+1,⟨hy,j+(i+1),by omega,g*(f*u⁻¹),s,?_⟩,by omega⟩
  rwa [mul_smul,mul_smul,inv_smul_smul,show l+1-(j+(i+1)) = l-i-j by omega]

variable [MeasurableSpace X] [Countable G]

theorem fast_borel (ha : BorelAction G X) (ma : MeasurableSet A)
    (D : Alphabet G) (e : ℤ) (n b : ℕ) : Borel (Fast D e A n b) := by
  induction n generalizing b with
  | zero => exact ma
  | succ n ih =>
    simp only [show Fast D e A (n+1) b = fun x => x ∈ A ∧
      ∃ k ≤ b+2, ∃ g, Word D k e g ∧ Fast D e A n (b+2-k) (g • x) by funext x; rw [Fast]]
    exact Borel.and ma (borel_ex fun k => (borel_const _).and
      (borel_ex fun g => (borel_const _).and ((ih _).comp (ha g))))

theorem travel_borel (ha : BorelAction G X) (ma : MeasurableSet A)
    (D : Alphabet G) (e : ℤ) (n l : ℕ) : Borel (Travel D e A n l) := by
  induction n generalizing l with
  | zero => exact Borel.and ma (borel_const _)
  | succ n ih =>
    change Borel fun x => x ∈ A ∧ ∃ k ≤ l, ∃ g, Word D k e g ∧ Travel D e A n (l-k) (g • x)
    exact Borel.and ma (borel_ex fun k => (borel_const _).and
      (borel_ex fun g => (borel_const _).and ((ih _).comp (ha g))))

theorem low_borel (ha : BorelAction G X) (ma : MeasurableSet A)
    (D : Alphabet G) (e : ℤ) (q : ℕ) : MeasurableSet (Low D e A q) :=
  Borel.and ma (fast_borel ha ma D e q 0).not

theorem score_borel (ha : BorelAction G X) (ma : MeasurableSet A)
    (D : Alphabet G) (e : ℤ) (i : ℕ) : Borel (Score D e A i) :=
  borel_ex fun _ => borel_ex fun _ => (travel_borel ha ma D e _ _).and (borel_const _)

omit [Countable G] in
theorem chooseCode {I : Type*} [Countable I] [Nonempty I]
    {P : X → I → Prop} (m : ∀ i, Borel fun x => P x i)
    (a : ∀ x, ∃ i, P x i) :
    ∃ f : X → I, Fibers f ∧ (∀ x, P x (f x)) ∧
      ∀ x y : X, (∀ i, P x i ↔ P y i) → f x = f y := by
  obtain ⟨z,onto⟩ := exists_surjective_nat I
  let Q (n) (x) := P x (z n)
  have u (x) : ∃ n, First Q n x := by
    obtain ⟨i,h⟩ := a x
    obtain ⟨n,rfl⟩ := onto i
    exact first_exists ⟨n,h⟩
  choose f hf using u
  refine ⟨fun x => z (f x),?_,fun x => (hf x).1,?_⟩
  · intro i
    have b := borel_first (P := Q) (fun n => m (z n))
    refine (borel_ex fun n => (b n).and (borel_const (z n = i))).congr ?_
    intro x
    exact ⟨fun ⟨_,v,e⟩ => (congrArg z ((hf x).unique v)).trans e,fun e => ⟨_,hf x,e⟩⟩
  intro x y eq
  have h : First Q (f y) x := ⟨(eq _).mpr (hf y).1,fun j hj t =>
    (hf y).2 j hj ((eq _).mp t)⟩
  exact congrArg z ((hf x).unique h)

omit [Countable G] in
theorem switch {I : Type*} {f g : X → I} (m : MeasurableSet A)
    (hf : Fibers f) (hg : Fibers g) : Fibers (fun x => if x ∈ A then f x else g x) := by
  intro i
  exact ((Borel.and m (hf i)).or ((Borel.not m).and (hg i))).congr
    fun x => by by_cases k : x ∈ A <;> simp [k, show A x ↔ x ∈ A from Iff.rfl]

omit [Countable G] in
theorem bundle {I J : Type*} [Countable I] {f : X → I → J} (m : ∀ i, Fibers fun x => f x i) :
    Fibers f := fun a => (borel_all fun i => m i (a i)).congr fun _ =>
      ⟨fun h => funext h,fun h i => congrFun h i⟩

omit [Countable G] in
theorem searchMax {f : ℕ → X → Prop} (m : ∀ i, Borel (f i)) (a : ∀ x ∈ A, f 0 x)
    (ma : MeasurableSet A) (bd : ∀ x ∈ A, ∀ i, f i x → i < q) :
    ∃ p : X → ℕ, Fibers p ∧ ∀ x ∈ A, f (p x) x ∧ ∀ i, f i x → i ≤ p x := by
  let P (x : X) (v : ℕ) := x ∈ A → f v x ∧ ∀ i, f i x → i ≤ v
  have h (v) : Borel fun x => P x v :=
    Borel.imp ma ((m v).and (borel_all fun i => (m i).imp (borel_const _)))
  have ex (x) : ∃ v, P x v := by
    by_cases u : x ∈ A
    · let s := (Finset.range q).filter fun i => f i x
      have good (i) (t : f i x) : i ∈ s := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (bd x u _ t),t⟩
      have n : s.Nonempty := ⟨_,good _ (a x u)⟩
      exact ⟨_,fun _ => ⟨(Finset.mem_filter.mp (s.max'_mem n)).2,fun i e =>
        s.le_max' i (good i e)⟩⟩
    exact ⟨0,fun v => (u v).elim⟩
  obtain ⟨p,b,e,_⟩ := chooseCode h ex
  exact ⟨_,b,e⟩

theorem low_color (ha : BorelAction G X) (ma : MeasurableSet A) (t : Test D)
    (ne : e ≠ 0) (q : ℕ) : Colorable (Arc D e) (Low D e A q) 4 := by
  have ml := low_borel ha ma D e q
  obtain ⟨p,b,r⟩ := searchMax (q := q) (score_borel ha ml D e)
    (fun _ hx => .base hx) ml (fun _ _ _ h => h.bound ne)
  let pp (i : ℕ) : Fin 4 := ⟨i%4,Nat.mod_lt _ (by decide)⟩
  refine ⟨_,b.map pp,?_⟩
  intro x hx y hy edge eq
  have h : p x % 4 = p y % 4 := congrArg Fin.val eq
  have l := (r x hx).2 _ ((r y hy).1.up edge hx)
  have u := (r y hy).2 _ ((r x hx).1.down t edge hy)
  omega

end Weiss.Ordered
end
end
