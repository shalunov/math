import CountCollapse

namespace InvariantsUniversality.CountArity.Dock.Ranked
open Set Function Relation
open scoped Classical
noncomputable section

variable {B I : Type} [MeasurableSpace B] [LinearOrder I]
abbrev W := List ℕ
abbrev Slot (I : Type) := Option (ℕ ⊕ I × W)
abbrev Level (I : Type) := ℕ ⊕ₗ WithTop I
abbrev base (n : ℕ) : Slot I := some (.inl n)
abbrev word (i : I) (u : W) : Slot I := some (.inr (i,u))
abbrev low (n : ℕ) : Level I := toLex (.inl n)
abbrev high (i : I) : Level I := toLex (.inr ↑i)
def ht : Slot I → Level I
  | none => toLex (.inr ⊤)
  | some (.inl n) => low n
  | some (.inr (i,_)) => high i

omit [LinearOrder I] in
theorem casesL {P : Level I → Prop} (a : ∀ n, P (low n)) (b : ∀ i, P (high i))
    (c : P (ht none)) (l : Level I) : P l := by
  obtain ⟨x,rfl⟩ := toLex.surjective l
  cases x with
  | inl n => exact a n
  | inr z => induction z using WithTop.recTopCoe with
    | top => exact c
    | coe i => exact b i

theorem high_lt (i : I) : high i < ht (none : Slot I) :=
  Sum.Lex.inr_lt_inr_iff.mpr (WithTop.coe_lt_top i)

variable (T : B → W → ℕ → Prop)

def arc (b : B) : Slot I → Slot I → Prop
  | _, none => False
  | none, some _ => True
  | some (.inl n), some (.inl k) => k < n
  | some (.inl _), some (.inr _) => False
  | some (.inr (_,u)), some (.inl k) => k % 2 = 0 ∨ T b u (k/2)
  | some (.inr (i,u)), some (.inr (j,v)) => j < i ∧ ∃ a, v = a :: u

omit [MeasurableSpace B] in
theorem lower (b : B) {p r : Slot I} (h : arc T b p r) : ht r < ht p := by
  rcases p with _|(_|⟨i,u⟩) <;> rcases r with _|(_|⟨j,v⟩) <;> simp only [arc,ht] at h ⊢
  · exact Sum.Lex.inl_lt_inr _ _
  · exact high_lt _
  · exact Sum.Lex.inl_lt_inl_iff.mpr h
  · exact Sum.Lex.inl_lt_inr _ _
  · exact Sum.Lex.inr_lt_inr_iff.mpr (WithTop.coe_lt_coe.mpr h.1)

omit [MeasurableSpace B] in
theorem cofinal (b : B) (p : Slot I) (l : Level I) (h : l < ht p) :
    ∃ r, arc T b p r ∧ l ≤ ht r := by
  induction l using casesL with
  | a n =>
    rcases p with _|(k|⟨i,u⟩)
    · exact ⟨base n,trivial,le_rfl⟩
    · exact ⟨base n,Sum.Lex.inl_lt_inl_iff.mp h,le_rfl⟩
    · refine ⟨base (2*n),Or.inl (by omega),Sum.Lex.inl_le_inl_iff.mpr ?_⟩
      omega
  | b j =>
    rcases p with _|(k|⟨i,u⟩)
    · exact ⟨word j [],trivial,le_rfl⟩
    · exact (lt_asymm h (Sum.Lex.inl_lt_inr _ _)).elim
    · have lt : j < i := WithTop.coe_lt_coe.mp (Sum.Lex.inr_lt_inr_iff.mp h)
      exact ⟨word j (0::u),⟨lt,0,rfl⟩,le_rfl⟩
  | c =>
    rcases p with _|(k|⟨i,u⟩)
    · exact (lt_irrefl _ h).elim
    · exact (lt_asymm h (Sum.Lex.inl_lt_inr _ _)).elim
    · exact (lt_asymm h (high_lt i)).elim

variable [Countable I] [WellFoundedLT I]
instance levels : Countable (Level I) := ofLex.injective.countable

def idx (I : Type) [Countable I] : ℕ ≃ Slot I :=
  let e : ℕ ≃ Slot I := Classical.choice nonempty_equiv_of_countable
  e.trans (Equiv.swap (e 0) none)

omit [LinearOrder I] [WellFoundedLT I] in
theorem zero : idx I 0 = none := by simp [idx]

variable (m : ∀ u n, MeasurableSet {b | T b u n})

def graph : Graph B (Level I) where
  wf := wellFounded_lt
  arc b n k := arc T b (idx I n) (idx I k)
  links := by
    intro n k
    rcases idx I n with _|(a|⟨i,u⟩) <;> rcases idx I k with _|(c|⟨j,v⟩)
    all_goals simp only [arc]
    all_goals first | exact MeasurableSet.const _ | exact (MeasurableSet.const _).union (m _ _)
  rooted := by
    intro b n
    by_cases h : idx I n = none
    · rw [(idx I).injective (h.trans zero.symm)]
    apply ReflTransGen.single
    rw [zero]
    cases e : idx I n with
    | none => contradiction
    | some => trivial
  ht p := ht (idx I p.2)
  law := by
    intro p l
    constructor
    · exact fun h k a => (lower T p.1 a).trans_le h
    · intro d
      by_contra! h
      obtain ⟨r,hr,le⟩ := cofinal T p.1 (idx I p.2) l h
      obtain ⟨k,rfl⟩ := (idx I).surjective r
      exact (not_lt.mpr le) (d k hr)

local notation "G" => graph (I := I) T m

def val (b : B) (p : Slot I) : (G).Node := (G).node (b,(idx I).symm p)
local notation "V" => val (I := I) T m

theorem height {b c : B} {p q : Slot I} (e : V b p = V c q) : ht p = ht q := by
  have d := congrArg (G).rank e
  change ht (idx I ((idx I).symm p)) = ht (idx I ((idx I).symm q)) at d
  simpa only [Equiv.apply_symm_apply] using d

theorem kids (b : B) (p : Slot I) (z : (G).Node) :
    z ∈ (G).kids (V b p) ↔ ∃ r, arc T b p r ∧ V b r = z := by
  rw [val,Graph.mem]
  change (∃ k, arc T b (idx I ((idx I).symm p)) (idx I k) ∧ (G).node (b,k) = z) ↔ _
  rw [Equiv.apply_symm_apply]
  constructor
  · rintro ⟨k,h,rfl⟩
    exact ⟨idx I k,h,by simp only [val,Equiv.symm_apply_apply]⟩
  · rintro ⟨r,h,rfl⟩
    exact ⟨(idx I).symm r,by simpa only [Equiv.apply_symm_apply] using h,rfl⟩

theorem sub (b c : B) (p q : Slot I) :
    (G).kids (V b p) ⊆ (G).kids (V c q) ↔
      ∀ r, arc T b p r → ∃ s, arc T c q s ∧ V b r = V c s := by
  constructor
  · intro h r hr
    obtain ⟨s,hs,e⟩ := (kids T m c q _).mp (h ((kids T m b p _).mpr ⟨r,hr,rfl⟩))
    exact ⟨s,hs,e.symm⟩
  · intro h z hz
    obtain ⟨r,hr,rfl⟩ := (kids T m b p _).mp hz
    obtain ⟨s,hs,e⟩ := h r hr
    exact (kids T m c q _).mpr ⟨s,hs,e.symm⟩

theorem baseEq (b c : B) (n : ℕ) : V b (base n) = V c (base n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply (G).ext
    ext z
    rw [kids,kids]
    apply exists_congr
    rintro (_|(k|⟨i,u⟩))
    · simp [arc]
    · apply and_congr_right
      intro h
      rw [show V b (base k) = V c (base k) from ih k h]
    · simp [arc]

theorem baseTag {b c : B} {n : ℕ} {s : Slot I} (e : V b (base n) = V c s) :
    s = base n := by
  have h := height T m e
  rcases s with _|(k|p)
  · exact (ne_of_lt (Sum.Lex.inl_lt_inr _ _) h).elim
  · have hk : n = k := Sum.inl.inj (toLex.injective h)
    rw [hk]
  · exact (ne_of_lt (Sum.Lex.inl_lt_inr _ _) h).elim

theorem wordTag {b c : B} {i : I} {u : W} {s : Slot I} (e : V b (word i u) = V c s) :
    ∃ v, s = word i v := by
  have h := height T m e
  rcases s with _|(k|⟨j,v⟩)
  · exact (ne_of_lt (high_lt _) h).elim
  · exact (ne_of_gt (Sum.Lex.inl_lt_inr _ _) h).elim
  · have eq : i = j := WithTop.coe_injective (Sum.inr.inj (toLex.injective h))
    exact ⟨v,by rw [eq]⟩

theorem moves (i : I) (b c : B) (u v : W) :
    (G).kids (V b (word i u)) ⊆ (G).kids (V c (word i v)) ↔
    (∀ n, T b u n → T c v n) ∧
    ∀ j : Iio i, ∀ a, ∃ d, V b (word j.val (a::u)) = V c (word j.val (d::v)) := by
  rw [sub]
  constructor
  · intro h
    constructor
    · intro n hn
      have dn : (2*n+1)/2 = n := by omega
      obtain ⟨s,hs,e⟩ := h (base (2*n+1)) (Or.inr (by rw [dn]; exact hn))
      rw [baseTag T m e] at hs
      change (2*n+1)%2 = 0 ∨ T c v ((2*n+1)/2) at hs
      simpa [dn] using hs
    · intro j a
      obtain ⟨s,hs,e⟩ := h (word j.val (a::u)) ⟨j.property,a,rfl⟩
      obtain ⟨w,rfl⟩ := wordTag T m e
      obtain ⟨d,rfl⟩ := hs.2
      exact ⟨d,e⟩
  · rintro ⟨bits,mov⟩ (_|(n|⟨j,w⟩)) h
    · exact False.elim h
    · exact ⟨base n,Or.imp_right (bits _) h,baseEq T m b c n⟩
    · obtain ⟨lt,a,rfl⟩ := h
      obtain ⟨d,e⟩ := mov ⟨j,lt⟩ a
      exact ⟨word j (d::v),⟨lt,d,rfl⟩,e⟩

end
end InvariantsUniversality.CountArity.Dock.Ranked
