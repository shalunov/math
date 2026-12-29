import RR.Graph
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR.Transport
namespace RR.Enum
noncomputable section
open scoped Classical

/-- Positive tests uniform in all numerical arguments. -/
def Test (P : Record → ℕ → Prop) := Operator (fun X => {k | P X k})
abbrev Num (f : ℕ → ℕ) := ∀ O, ActualTotalRecursiveIn O f
abbrev Dec (p : ℕ → Prop) := ∀ O, Check O p

variable {P Q : Record → ℕ → Prop} {f g : ℕ → ℕ} {O : Set (ℕ →. ℕ)} {A : ℕ → Record}

theorem CE.read (h : CE O A) (a : ActualTotalRecursiveIn O f) (b : ActualTotalRecursiveIn O g) :
    Semi O (fun k => g k ∈ A (f k)) := by
  unfold CE at h
  simpa only [Nat.unpair_pair] using h.sub (a.pair b)

theorem Test.congr (h : Test P) (e : ∀ X k, P X k ↔ Q X k) : Test Q :=
  (show P = Q from funext fun X => funext fun i => propext (e X i)) ▸ h

theorem test_check {p : ℕ → Prop} (a : Dec p) : Test (fun _ n => p n) :=
  ⟨fun _ _ h => ⟨∅,by simp,fun _ _ => h⟩,fun O _ _ => semi_check ((a O).reindex .right)⟩

theorem test_mem (a : Num f) : Test (fun X n => f n ∈ X) :=
  ⟨fun n _ h => ⟨{f n},by simpa using h,fun _ u => u (by simp)⟩,
    fun O _ h => h.read .left ((a O).comp .right)⟩

theorem Test.sub (h : Test P) (a : Num f) : Test (fun X n => P X (f n)) :=
  ⟨fun n => h.1 (f n),fun O A p => (h.2 O A p).read .left ((a O).comp .right)⟩

theorem Test.and (h : Test P) (u : Test Q) : Test (fun X n => P X n ∧ Q X n) := by
  refine ⟨fun n X p => ?_,fun O A a => Semi.and (h.2 O A a) (u.2 O A a)⟩
  obtain ⟨d,b,c⟩ := h.1 n X p.1
  obtain ⟨s,g,k⟩ := u.1 n X p.2
  refine ⟨d ∪ s,by simpa using Set.union_subset b g,fun Y l => ?_⟩
  rw [Finset.coe_union,Set.union_subset_iff] at l
  exact ⟨c Y l.1,k Y l.2⟩

theorem Test.or (h : Test P) (u : Test Q) : Test (fun X n => P X n ∨ Q X n) := by
  refine ⟨fun n X p => ?_,fun O A a => Semi.or (h.2 O A a) (u.2 O A a)⟩
  rcases p with l|r
  · obtain ⟨d,b,c⟩ := h.1 n X l
    exact ⟨d,b,fun Y g => Or.inl (c Y g)⟩
  obtain ⟨d,b,c⟩ := u.1 n X r
  exact ⟨d,b,fun Y g => Or.inr (c Y g)⟩

variable {U : Record → ℕ → ℕ → Prop}
theorem test_ex (h : Test (fun X n => U X n.unpair.1 n.unpair.2)) :
    Test (fun X i => ∃ j, U X i j) := by
  constructor
  · rintro i X ⟨j,u⟩
    have p : U X (Nat.pair i j).unpair.1 (Nat.pair i j).unpair.2 := by simpa using u
    obtain ⟨d,b,c⟩ := h.1 _ _ p
    refine ⟨d,b,fun Y g => ⟨j,?_⟩⟩
    simpa only [Nat.unpair_pair,Set.mem_ofPred_eq] using c Y g
  intro O A a
  unfold CE
  simp only [Set.mem_ofPred_eq]
  apply semi_ex
  simpa only [Nat.unpair_pair,Set.mem_ofPred_eq] using
    (h.2 O A a).read (projL .left) (.pair (projR .left) .right)

theorem test_all (b : Num f) (h : Test (fun X n => U X n.unpair.1 n.unpair.2)) :
    Test (fun X i => ∀ j < f i, U X i j) := by
  constructor
  · intro i X p
    have a (j : ℕ) : Positive {Y | U Y i j} := by
      simpa only [Nat.unpair_pair,Set.mem_ofPred_eq] using h.1 (Nat.pair i j)
    obtain ⟨d,e,g⟩ := finite_witness (P:=fun j Y => U Y i j) (Finset.range (f i)) a X
      (fun j hj => p j (Finset.mem_range.mp hj))
    exact ⟨d,e,fun Y l j hj => g Y l j (Finset.mem_range.mpr hj)⟩
  intro O A a
  unfold CE
  simp only [Set.mem_ofPred_eq]
  apply semi_all ((b O).comp .right)
  simpa only [Nat.unpair_pair,Set.mem_ofPred_eq] using
    (h.2 O A a).read (projL .left) (.pair (projR .left) .right)

def columns (X Y : Record) : Record :=
  {p | (p.unpair.1 = 0 ∧ p.unpair.2 ∈ X) ∨ (p.unpair.1 = 1 ∧ p.unpair.2 ∈ Y)}

@[simp] theorem col_zero (X Y : Record) (i : ℕ) : Nat.pair 0 i ∈ columns X Y ↔ i ∈ X := by
  simp [columns]
@[simp] theorem col_one (X Y : Record) (i : ℕ) : Nat.pair 1 i ∈ columns X Y ↔ i ∈ Y := by
  simp [columns]

theorem col_left (X Y : Record) : Reduces X (columns X Y) :=
  ⟨fun Z => {k | Nat.pair 0 k ∈ Z},test_mem (fun _ => .pair (.const 0) .id),
    Set.ext fun i => col_zero _ _ i⟩

theorem col_right (X Y : Record) : Reduces Y (columns X Y) :=
  ⟨fun Z => {k | Nat.pair 1 k ∈ Z},test_mem (fun _ => .pair (.const 1) .id),
    Set.ext fun i => col_one _ _ i⟩

theorem col_pair {X Y Z : Record} (h : Reduces X Z) (u : Reduces Y Z) :
    Reduces (columns X Y) Z := by
  obtain ⟨F,d,rfl⟩ := h
  obtain ⟨G,e,rfl⟩ := u
  have a : Test (fun W k => k ∈ F W) := d
  have b : Test (fun W k => k ∈ G W) := e
  exact ⟨fun W => columns (F W) (G W),
    ((test_check (fun _ => Check.eq .left (.const 0))).and (a.sub fun _ => .right)).or
    ((test_check (fun _ => Check.eq .left (.const 1))).and (b.sub fun _ => .right)),rfl⟩

end
end RR.Enum
