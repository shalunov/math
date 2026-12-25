import IU634Charts

/-! # Chapter 6, Lemma 6.3.4 — the square through stage n -/

namespace InvariantsUniversality.Chapter6.Thinning

open Function
noncomputable section

abbrev Rows := ℕ → Finset ℕ

/-- Eventual equality in one row and in the countable product. -/
def E0 (x y : C) : Prop := ∃ N, ∀ i ≥ N, x i = y i

def RowsE0 (x y : Grid) : Prop := ∀ j, E0 (x j) (y j)

/-- The two labels on row j can both occur only if the test has a
marker belonging to D j. No finiteness is assumed for the set of slots. -/
structure Test (D : Rows) where
  use : Set (ℕ × Bool)
  marker : Option ℕ
  doubled : ∀ j, (j,false) ∈ use → (j,true) ∈ use →
    ∃ k, marker = some k ∧ k ∈ D j
  U : Set (↥use → C)
  ho : IsOpen U
  hd : Dense U

variable {D : Rows}

def Test.images (t : Test D) (F : Grid → Grid) (x : Bool → Grid) (s : ↥t.use) : C :=
  F (x s.val.2) s.val.1

def Test.trigger (t : Test D) (x : Bool → Grid) : Prop :=
  ∀ k, t.marker = some k → ¬ E0 (x false k) (x true k)

def Test.split (t : Test D) (n : ℕ) (x : Bool → Grid) : Prop :=
  ∀ k, t.marker = some k → k ≤ n ∧ x false k n ≠ x true k n

theorem Test.late_split {t : Test D} {x : Bool → Grid} (h : t.trigger x) (b : ℕ) :
    ∃ n ≥ b, t.split n x := by
  cases he : t.marker with
  | none => exact ⟨b, le_rfl, fun k hk => by simp [he] at hk⟩
  | some k =>
    have hx := h k he
    unfold E0 at hx
    push Not at hx
    obtain ⟨n,hn,hne⟩ := hx (max b k)
    refine ⟨n,(le_max_left _ _).trans hn,?_⟩
    intro l hl
    have : l = k := Option.some.inj (hl.symm.trans he)
    subst l
    exact ⟨(le_max_right _ _).trans hn,hne⟩

/-- Two words store the current bits on the permitted rows and the
strictly earlier bits of the row being activated. Unused bits are zero. -/
abbrev Key (n : ℕ) := (Fin (n+1) → Bool) × (Fin (n+1) → Bool)

def key (D : Rows) (n j : ℕ) (x : Grid) : Key n :=
  (fun i => if i.val ∈ D j then x i.val n else false,
   fun i => if j = n ∧ i.val < n then x n i.val else false)

def Agree (n : ℕ) (x y : Grid) : Prop :=
  ∀ j < n, ∀ i < n, x j i = y j i

theorem Agree.weaken {n : ℕ} {x y : Grid} (h : Agree (n+1) x y) : Agree n x y :=
  fun j hj i hi => h j (by omega) i (by omega)

theorem Agree.key_eq {n : ℕ} {x y : Grid} (h : Agree (n+1) x y) (D : Rows) (j : ℕ) :
    key D n j x = key D n j y := by
  apply Prod.ext
  · funext i
    simp only [key, h i.val i.isLt n (by omega)]
  · funext i
    simp only [key, h n (by omega) i.val i.isLt]

theorem key_local {x y : Grid} {j n : ℕ} (hj : j ∈ D j)
    (h : ∀ r ∈ D j, x r = y r) : key D n j x = key D n j y := by
  apply Prod.ext
  · funext i
    by_cases hi : i.val ∈ D j
    · simp [key, hi, h _ hi]
    · simp [key, hi]
  · funext i
    by_cases he : j = n
    · subst n
      simp [key, h _ hj]
    · simp [key, he]

theorem key_tail {x y : Grid} {j n : ℕ} (hj : j < n)
    (h : ∀ r ∈ D j, x r n = y r n) : key D n j x = key D n j y := by
  apply Prod.ext
  · funext i
    by_cases hi : i.val ∈ D j
    · simp [key, hi, h _ hi]
    · simp [key, hi]
  · funext i
    simp [key, hj.ne]

/-- The split distinguishes exactly the two addresses which could otherwise
collide in a doubled row. -/
theorem Test.distinct {t : Test D} {n : ℕ} {x : Bool → Grid} (h : t.split n x) :
    Injective (fun s : ↥t.use => (s.val.1, key D n s.val.1 (x s.val.2))) := by
  rintro ⟨⟨j,a⟩,ha⟩ ⟨⟨l,b⟩,hb⟩ he
  have hj : j = l := congrArg Prod.fst he
  subst l
  have hk : key D n j (x a) = key D n j (x b) := congrArg Prod.snd he
  have diff (h0 : (j,false) ∈ t.use) (h1 : (j,true) ∈ t.use) :
      key D n j (x false) ≠ key D n j (x true) := by
    obtain ⟨k,hm,hd⟩ := t.doubled j h0 h1
    obtain ⟨hle,hne⟩ := h k hm
    intro heq
    apply hne
    simpa [key, hd] using congrFun (congrArg Prod.fst heq) (⟨k,by omega⟩ : Fin (n+1))
  cases a <;> cases b
  · rfl
  · exact (diff ha hb hk).elim
  · exact (diff hb ha hk.symm).elim
  · rfl

/-- The already fixed square has side at least n. All its words depend
only on inputs strictly before stage n. -/
structure Stage (n : ℕ) where
  cut : ℕ
  bound : n ≤ cut
  word : Grid → Grid
  known : ∀ {x y}, Agree n x y → word x = word y

abbrev Square (n : ℕ) := Fin (n+1) → Fin (n+1) → Bool

def restrict (n : ℕ) (x : Grid) : Square n := fun j i => x j.val i.val

def fill {n : ℕ} (u : Square n) : Grid :=
  fun j i => if h : j < n+1 ∧ i < n+1 then u ⟨j,h.1⟩ ⟨i,h.2⟩ else false

theorem fill_agree (n : ℕ) (x : Grid) : Agree (n+1) (fill (restrict n x)) x := by
  intro j hj i hi
  simp [fill, restrict, hj, hi]

abbrev Schedule (D : Rows) := ℕ → Test D

def Jobs (T : Schedule D) (n : ℕ) :=
  {u : Fin (n+1) × (Bool → Square n) //
    (T u.1.val).split n (fun b => fill (u.2 b))}

instance (T : Schedule D) (n : ℕ) : Finite (Jobs T n) := by
  unfold Jobs
  infer_instance

def demand {n : ℕ} (T : Schedule D) (p : Stage n) (a : Jobs T n) : Demand (Key n) :=
  let t := T a.val.1.val
  let z := fun b => fill (a.val.2 b)
  { use := t.use
    U := t.U
    ho := t.ho
    hd := t.hd
    addr := fun s => (s.val.1, key D n s.val.1 (z s.val.2))
    row := fun _ => rfl
    inj := Test.distinct a.property
    old := t.images p.word z }

end
end InvariantsUniversality.Chapter6.Thinning
