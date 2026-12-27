import CountAlign

namespace InvariantsUniversality.CountArity.Dock.Ranked
open Set Function
open scoped Classical
noncomputable section

def col (s t : Hat) (r : Cantor) : Set Bool := {b | r ∈ (if b then t else s).val}
def gen (s t : Hat) := insert ∅ (insert univ (range (col s t)))
def shape (s t : Hat) := {p | ∃ d ⊆ gen s t, ⋂₀ d = p}

theorem send {s t u v : Hat} (l : u.val ⊆ v.val → s.val ⊆ t.val)
    (r : v.val ⊆ u.val → t.val ⊆ s.val) : gen s t ⊆ gen u v := by
  rintro _ (rfl|rfl|⟨a,rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  by_cases ha : a ∈ s.val <;> by_cases hb : a ∈ t.val
  · right; left
    ext i
    cases i <;> simp [col,ha,hb]
  · obtain ⟨b,h,k⟩ := not_subset.mp (show ¬u.val ⊆ v.val from fun z => hb (l z ha))
    exact Or.inr (Or.inr ⟨b,by ext i; cases i <;> simp [col,ha,hb,h,k]⟩)
  · obtain ⟨b,h,k⟩ := not_subset.mp (show ¬v.val ⊆ u.val from fun z => ha (r z hb))
    exact Or.inr (Or.inr ⟨b,by ext i; cases i <;> simp [col,ha,hb,h,k]⟩)
  · left
    ext i
    cases i <;> simp [col,ha,hb]

def Mixed := ∀ (J K : Type) [Countable J] [Countable K] (h : J → X → Hat)
  (p : K → X → X → Bool), (∀ j, ListLift (h j)) →
  (∀ k, Measurable (fun b : Names × Names => p k (x b.1) (x b.2))) →
  ∃ (e : Hat ↪ X) (g : Row → Row), Measurable g ∧
    (∀ b, read (g b) = (e (allRows b)).val) ∧ Join.Locality (fun j => h j ∘ e) ∧
    ∀ k s t u v, s ≠ t → u ≠ v → shape s t = shape u v →
      p k (e s) (e t) = p k (e u) (e v)

theorem project (o : Mixed) : Join.UnaryProjection := by
  intro J _ h lift
  obtain ⟨e,g,m,readback,loc,_⟩ :=
    o J Unit h (fun _ _ _ => false) lift (fun _ => measurable_const)
  exact ⟨e,g,m,readback,loc⟩

theorem narrow {I N : Type} [Countable I] (o : Mixed) (f : I → X → N)
    (test : ∀ i, MeasurableSet {b : Names × Names | f i (x b.1) = f i (x b.2)}) :
    Thin f := by
  refine flagThin ?_ f test
  intro K _ p mp
  let b (k : K) (s t : X) := decide (p k s t)
  have mb (k : K) : Measurable (fun a : Names × Names => b k (x a.1) (x a.2)) := by
    apply measurable_to_countable'
    intro w
    change MeasurableSet {a : Names × Names | b k (x a.1) (x a.2) = w}
    cases w
    · simp only [b,decide_eq_false_iff_not]; exact (mp k).compl
    · simp only [b,decide_eq_true_iff]; exact mp k
  obtain ⟨e,g,mg,readback,_,ans⟩ :=
    o Empty K (fun j => nomatch j) b (fun j => nomatch j) mb
  have inf (a : Row) : (read (g a)).Infinite := readback a ▸ (e (allRows a)).property.2
  refine ⟨e,⟨e.injective,fun a => ⟨g a,inf a⟩,mg.subtype_mk,fun a =>
    Subtype.ext (readback a)⟩,?_⟩
  intro k s t u v st uv l r
  have d : gen s t = gen u v := Subset.antisymm (send l.mpr r.mpr) (send l.mp r.mp)
  have eq := ans k s t u v st uv (by unfold shape; rw [d])
  exact ⟨fun h => of_decide_eq_true (eq.symm.trans (decide_eq_true h)),
    fun h => of_decide_eq_true (eq.trans (decide_eq_true h))⟩

abbrev D := W → ℕ → Bool
abbrev P := ℕ ⊕ (ℕ × ℕ) ⊕ (W × ℕ)

variable {B I : Type} [MeasurableSpace B] [LinearOrder I] [Countable I] [WellFoundedLT I]

theorem connect (E : Setoid B) (M : B → D)
    (probe : D → W → P → Prop) (R : I → D → W → D → W → Prop)
    (mb : ∀ u z, MeasurableSet {b | probe (M b) u z})
    (eqn : ∀ i F u F' v, R i F u F' v = ((∀ z, probe F u z ↔ probe F' v z) ∧
      ∀ j : Iio i, (∀ a, ∃ d, R j.val F (a::u) F' (d::v)) ∧
        (∀ d, ∃ a, R j.val F (a::u) F' (d::v))))
    (classifies : ∀ b c, E.r b c ↔ ∀ i,
      (∀ u, ∃ v, R i (M b) u (M c) v) ∧ (∀ v, ∃ u, R i (M c) v (M b) u)) :
    let q := Quotient.mk E
    let L := incl (fun i b u c v => R i (M b) u (M c) v)
    ∃ (N : Type) (H : HC (Quotient E) N (Level I)),
      H.Reader q ∧ H.subTests q ∧
      (∀ i b c, H.L (high i) (q b) ⊆ H.L (high i) (q c) ↔ L i b c) ∧
      (∀ b c, H.edge (q b) (q c) ↔ ∃ i, (∀ j < i, L j b c ∧ L j c b) ∧
        ¬(L i b c ∧ L i c b) ∧ (L i b c ∨ L i c b)) ∧
      (Mixed → Join.UnaryProjection ∧ ∀ c, Copy q c → Thin (fun i => H.L i ∘ c)) := by
  let num : ℕ ≃ P := Classical.choice nonempty_equiv_of_countable
  let T (b : B) (u : W) (n : ℕ) := probe (M b) u (num n)
  let A (i : I) (b : B) (u : W) (c : B) (v : W) := R i (M b) u (M c) v
  have m (u n) : MeasurableSet {b | T b u n} := mb u (num n)
  have step (i b u c v) : A i b u c v ↔ (∀ n, T b u n ↔ T c v n) ∧ ∀ j : Iio i,
      (∀ a, ∃ d, A j.val b (a::u) c (d::v)) ∧ (∀ d, ∃ a, A j.val b (a::u) c (d::v)) := by
    unfold A T
    rw [eqn]
    exact and_congr_left' ⟨fun h n => h (num n),fun h z => by
      obtain ⟨n,rfl⟩ := num.surjective z
      exact h n⟩
  have cl (b c) : E.r b c ↔ ∀ i, incl A i b c ∧ incl A i c b := classifies b c
  obtain ⟨r,s,t⟩ := sameHost m step cl
  exact ⟨_,_,r,s,levelSub m step cl,pair m step cl,
    fun o => ⟨project o,fun c hc => narrow o _ (t c hc)⟩⟩

end
end InvariantsUniversality.CountArity.Dock.Ranked
