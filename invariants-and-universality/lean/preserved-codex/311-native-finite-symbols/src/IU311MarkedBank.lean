import IU311FiniteSymbols

open Set Function
open InvariantsUniversality.GregoryFragment InvariantsUniversality.GregoryCollapse
open IU311FiniteSymbols
open scoped Classical Topology

namespace IU311MarkedBank

def skip (r k : ℕ) : ℕ := if k < r then k else k+1

theorem skip_ne (r k : ℕ) : skip r k ≠ r := by
  unfold skip
  split <;> omega

theorem skip_injective (r : ℕ) : Injective (skip r) := by
  intro a b h
  unfold skip at h
  split at h <;> split at h <;> omega

theorem skip_image (r m : ℕ) (hm : m ≠ r) : ∃ k, skip r k = m := by
  by_cases h : m < r
  · exact ⟨m, ite_eq_left h⟩
  · refine ⟨m-1,?_⟩
    have hn : ¬ m-1 < r := by omega
    unfold skip
    rw [ite_eq_right hn]
    omega

/-- Reserve one entire Cantor slice, not a single removed point.
For density it suffices to invoke abundance on a singleton symbol. -/
noncomputable def remaining {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U) (r : ℕ) :
    ActualThreeColumnBank U where
  point m x := B.point (skip r m) x
  continuous_slice m := B.continuous_slice (skip r m)
  independent := by
    intro p q h
    have e : (skip r p.1,p.2) = (skip r q.1,q.2) := B.independent h
    exact Prod.ext (skip_injective r (Prod.mk.inj e).1) (Prod.mk.inj e).2
  abundant := by
    intro S hS V hV hn F hF
    obtain ⟨x,hx⟩ := hS
    obtain ⟨y,hy,⟨m,z,hz,eq⟩,notIn⟩ :=
      B.abundant {x} ⟨x,Set.mem_singleton x⟩ V hV hn
        (insert (B.point r x) F) (hF.insert _)
    have ex : z = x := Set.mem_singleton_iff.mp hz
    subst z
    have hm : m ≠ r := by
      intro e
      apply notIn
      exact Set.mem_insert_iff.mpr (Or.inl (by simpa [e] using eq.symm))
    obtain ⟨k,hk⟩ := skip_image r m hm
    exact ⟨y,hy,⟨k,x,hx,by change B.point (skip r k) x = y; rwa [hk]⟩,
      fun v => notIn (Set.mem_insert_of_mem _ v)⟩
  good := by
    intro j p hp
    apply B.good j p
    intro i
    obtain ⟨m,x,h⟩ := hp i
    exact ⟨skip r m,x,h⟩

theorem reserved_disjoint {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    (r : ℕ) (S : Set Cantor) :
    Disjoint (range (B.point r)) (stock (remaining B r) S) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨F,_,⟨m,eq⟩⟩
  have e : (skip r m,code F) = (r,x) := B.independent eq
  exact skip_ne _ _ (Prod.mk.inj e).1

noncomputable def reservedCantor {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U) (r : ℕ) :
    Cantor ≃ₜ range (B.point r) := by
  have h : Injective (B.point r) := by
    intro x y e
    have q : (r,x) = (r,y) := B.independent e
    exact (Prod.mk.inj q).2
  let e : Cantor ≃ range (B.point r) := Equiv.ofInjective (B.point r) h
  have c : Continuous e := (B.continuous_slice r).subtype_mk (fun x => mem_range_self x)
  exact c.homeoOfEquivCompactToT2

theorem collar_of_reserved {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    {r : ℕ} {S : Set Cantor} {y : Cantor}
    (h : y ∈ range (B.point r) ∪ stock (remaining B r) S) :
    ∃ m x, B.point m x = y := by
  rcases h with ⟨x,rfl⟩ | ⟨F,_,⟨m,hm⟩⟩
  · exact ⟨r,x,rfl⟩
  · exact ⟨skip r m,code F,hm⟩

theorem stock_fresh {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U) (r : ℕ)
    (S : Set Cantor) {V : Set Cantor} (hV : IsOpen V) (hn : V.Nonempty)
    {F : Set Cantor} (hF : F.Finite) :
    ∃ y ∈ V, y ∈ stock (remaining B r) S ∧ y ∉ F := by
  obtain ⟨y,hy,⟨m,z,hz,eq⟩,notIn⟩ :=
    (remaining B r).abundant {code (∅ : Finset Cantor)} (singleton_nonempty _)
      V hV hn F hF
  have e : z = code (∅ : Finset Cantor) := Set.mem_singleton_iff.mp hz
  subst z
  exact ⟨y,hy,⟨∅,by simp,⟨m,eq⟩⟩,notIn⟩

def columnSupply {α : Type*} {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    (r : ℕ) (S : α → Set Cantor) (A : Set α) : Set Cantor :=
  {y | ∃ F : Finset Cantor, meetColumn S F = A ∧ y ∈ block (remaining B r) F}

theorem columnSupply_spec {α : Type*} {U : ℕ → Set ValueList}
    (B : ActualThreeColumnBank U) (r m : ℕ) (S : α → Set Cantor)
    (A : Set α) (F : Finset Cantor) :
    (remaining B r).point m (code F) ∈ columnSupply B r S A ↔ meetColumn S F = A := by
  constructor
  · rintro ⟨G,hG,⟨j,h⟩⟩
    have e : ((j,G) : ℕ × Finset Cantor) = (m,F) :=
      placement_injective (remaining B r) h
    exact (Prod.mk.inj e).2 ▸ hG
  · intro h
    exact ⟨F,h,⟨m,rfl⟩⟩

theorem columnSupply_disjoint {α : Type*} {U : ℕ → Set ValueList}
    (B : ActualThreeColumnBank U) (r : ℕ) (S : α → Set Cantor)
    {A A' : Set α} (ne : A ≠ A') :
    Disjoint (columnSupply B r S A) (columnSupply B r S A') := by
  rw [Set.disjoint_left]
  rintro _ ⟨F,hF,⟨m,rfl⟩⟩ h
  exact ne (hF.symm.trans ((columnSupply_spec B r m S A' F).mp h))

theorem columnSupply_fresh {α : Type*} {U : ℕ → Set ValueList}
    (B : ActualThreeColumnBank U) (r : ℕ) (S : α → Set Cantor) {A : Set α}
    (hA : A ∈ range (meetColumn S)) {V : Set Cantor} (hV : IsOpen V)
    (hn : V.Nonempty) {T : Set Cantor} (hT : T.Finite) :
    ∃ y ∈ V, y ∈ columnSupply B r S A ∧ y ∉ T := by
  obtain ⟨F,rfl⟩ := hA
  obtain ⟨y,hy,⟨m,z,hz,eq⟩,notIn⟩ :=
    (remaining B r).abundant {code F} (singleton_nonempty _) V hV hn T hT
  have e : z = code F := Set.mem_singleton_iff.mp hz
  subst z
  exact ⟨y,hy,⟨F,rfl,⟨m,eq⟩⟩,notIn⟩

theorem columnSupply_collar {α : Type*} {U : ℕ → Set ValueList}
    (B : ActualThreeColumnBank U) (r : ℕ) (S : α → Set Cantor) {A : Set α}
    {y : Cantor} (hy : y ∈ columnSupply B r S A) :
    ∃ m x, B.point m x = y := by
  obtain ⟨F,_,⟨m,h⟩⟩ := hy
  exact ⟨skip r m,code F,h⟩

/-- Arbitrary scheduled occupied columns. Previously fixed marked points
remain intact, including entries from the reserved Cantor slice. -/
theorem extend_stock_boxes {ι : Type*} {U : ℕ → Set ValueList}
    (B : ActualThreeColumnBank U) (A : ι → Set Cantor) (σ : ℕ → ι)
    (fresh : ∀ i (V : Set Cantor), IsOpen V → V.Nonempty →
      ∀ T : Set Cantor, T.Finite → ∃ y ∈ V, y ∈ A i ∧ y ∉ T)
    (source : ∀ i y, y ∈ A i → ∃ m x, B.point m x = y)
    (p : CollapseCondition Cantor) (collar : ∀ i : Fin p.width, ∃ m x, B.point m x = p.read i)
    (box : ℕ → Set Cantor) (ok : ∀ i, IsOpen (box i) ∧ (box i).Nonempty) (n : ℕ) :
    ∃ q : CollapseCondition Cantor, q ≤ p ∧ q.width = p.width + n ∧
      (∀ i : Fin q.width, ∃ m x, B.point m x = q.read i) ∧
      ∀ i : Fin q.width, p.width ≤ i.val →
        q.read i ∈ A (σ i.val) ∧ q.read i ∈ box (i.val-p.width) := by
  induction n with
  | zero => exact ⟨p,le_rfl,(Nat.add_zero _).symm,collar,fun i hi => (not_le_of_gt i.isLt hi).elim⟩
  | succ n ih =>
    obtain ⟨q,hqp,wq,iq,placed⟩ := ih
    obtain ⟨y,hy,ys,new⟩ := fresh (σ q.width) (box n) (ok n).1 (ok n).2 (range q.read) (finite_range q.read)
    let t := q.snoc y new
    have hq : t ≤ q := q.snoc_le y new
    have wt : t.width = p.width + (n+1) := congrArg (fun a => a+1) wq
    have kept (i : Fin t.width) :
        (∃ k : Fin q.width, k.val=i.val ∧ t.read i=q.read k) ∨
        (i.val=q.width ∧ t.read i=y) := by
      by_cases hi : i.val < q.width
      · obtain ⟨hi',he⟩ := CollapseCondition.old_slot hq i.val hi
        exact Or.inl ⟨⟨i.val,hi⟩,rfl,he⟩
      · have e : i = Fin.last q.width := Fin.ext (by
          have ob := i.isLt
          change i.val < q.width+1 at ob
          change i.val = q.width
          omega)
        subst i
        exact Or.inr ⟨rfl,q.snoc_new_slot y new⟩
    refine ⟨t,hq.trans hqp,wt,?_,?_⟩
    · intro i
      rcases kept i with ⟨k,_,e⟩ | ⟨_,e⟩
      · rw [e]; exact iq k
      · rw [e]; exact source (σ q.width) y ys
    · intro i hi
      rcases kept i with ⟨k,e,hk⟩ | ⟨e,hk⟩
      · rw [hk,← e]
        exact placed k (e ▸ hi)
      · rw [hk,e,wq,Nat.add_sub_cancel_left]
        exact ⟨wq ▸ ys,hy⟩

/-- Each open test is secured by a true end extension, on every completion.
The schedule need not have three rows. -/
theorem extend_marked_test {ι : Type*} {U : ℕ → Set ValueList}
    (B : ActualThreeColumnBank U) (A : ι → Set Cantor) (σ : ℕ → ι)
    (fresh : ∀ i (V : Set Cantor), IsOpen V → V.Nonempty →
      ∀ T : Set Cantor, T.Finite → ∃ y ∈ V, y ∈ A i ∧ y ∉ T)
    (source : ∀ i y, y ∈ A i → ∃ m x, B.point m x = y)
    (p : CollapseCondition Cantor) (hp : ∀ i : Fin p.width, ∃ m x, B.point m x = p.read i)
    (j : ℕ) :
    ∃ q : CollapseCondition Cantor, q ≤ p ∧
      (∀ i : Fin q.width, ∃ m x, B.point m x = q.read i) ∧
      (∀ i : Fin q.width, p.width ≤ i.val → q.read i ∈ A (σ i.val)) ∧
      ∀ z : ValueList, actualPrefixRead q z → z ∈ U j := by
  let W : Set ValueList := {x | actualArrayPrefixJoin p.width (p.read,x) ∈ U j}
  have hw : IsOpen W ∧ Dense W := B.good j p hp
  obtain ⟨x,hx⟩ := hw.2.nonempty
  obtain ⟨n,O,hO,inside⟩ := actual_array_open_prefix_box W hw.1 hx
  let box (i : ℕ) := if h : i<n then O ⟨i,h⟩ else univ
  have hb (i : ℕ) : IsOpen (box i) ∧ (box i).Nonempty := by
    by_cases h : i<n
    · simpa only [box,dite_eq_left h] using
        And.intro (hO ⟨i,h⟩).1 ⟨x i,(hO ⟨i,h⟩).2⟩
    · simp [box,h]
  obtain ⟨q,hq,wq,cq,insideBox⟩ := extend_stock_boxes B A σ fresh source p hp box hb n
  refine ⟨q,hq,cq,fun i hi => (insideBox i hi).1,?_⟩
  intro z hz
  let tail : ValueList := fun i => z (p.width+i)
  have htail : tail ∈ W := by
    apply inside tail
    intro i
    let k : Fin q.width := ⟨p.width+i.val,by rw [wq]; exact Nat.add_lt_add_left i.isLt _⟩
    have he : k.val-p.width = i.val := Nat.add_sub_cancel_left _ _
    have hit := (insideBox k (Nat.le_add_right _ _)).2
    rw [he] at hit
    have read := hz k
    change tail i.val = q.read k at read
    simpa only [read,box,dite_eq_left i.isLt] using hit
  have old : actualPrefixRead p z := by
    intro i
    obtain ⟨h,e⟩ := CollapseCondition.old_slot hq i.val i.isLt
    exact (hz ⟨i.val,h⟩).trans e
  have eq := actualPrefixRead_as_join p z old
  exact eq ▸ htail

/-- Apply the finite extension to the true, pairwise disjoint meet-column
supplies of a fixed actual Cantor family, preserving any previously marked prefix. -/
theorem extend_actual_column_test {α ι : Type*} {U : ℕ → Set ValueList}
    (B : ActualThreeColumnBank U) (r : ℕ) (S : α → Set Cantor)
    (A : ι → Set α) (hA : ∀ i, A i ∈ range (meetColumn S)) (σ : ℕ → ι)
    (p : CollapseCondition Cantor)
    (hp : ∀ i : Fin p.width, ∃ m x, B.point m x = p.read i) (j : ℕ) :
    ∃ q : CollapseCondition Cantor, q ≤ p ∧
      (∀ i : Fin q.width, ∃ m x, B.point m x = q.read i) ∧
      (∀ i : Fin q.width, p.width ≤ i.val → q.read i ∈ columnSupply B r S (A (σ i.val))) ∧
      ∀ z : ValueList, actualPrefixRead q z → z ∈ U j := by
  apply extend_marked_test B (fun i => columnSupply B r S (A i)) σ
    (fun i _ hv hn _ ht => columnSupply_fresh B r S (hA i) hv hn ht)
    (fun _ _ h => columnSupply_collar B r S h) p hp j

end IU311MarkedBank

#print axioms IU311MarkedBank.remaining
#print axioms IU311MarkedBank.reservedCantor
#print axioms IU311MarkedBank.reserved_disjoint
#print axioms IU311MarkedBank.extend_marked_test
#print axioms IU311MarkedBank.columnSupply_disjoint
#print axioms IU311MarkedBank.extend_actual_column_test
namespace IU311MarkedBank

theorem prefixRead_mono {p q : CollapseCondition Cantor} (h : q ≤ p)
    {z : ValueList} (read : actualPrefixRead q z) : actualPrefixRead p z := by
  intro i
  obtain ⟨u,e⟩ := CollapseCondition.old_slot h i.val i.isLt
  exact (read ⟨i.val,u⟩).trans e

/-- An arbitrary scheduled column family, possibly preceded by a fixed
reserved marked prefix. All three supply requirements are later discharged
for the actual finite-meet column sets. -/
structure Roster {ι : Type*} {U : ℕ → Set ValueList}
    (B : ActualThreeColumnBank U) where
  A : ι → Set Cantor
  σ : ℕ → ι
  fresh : ∀ i (V : Set Cantor), IsOpen V → V.Nonempty →
    ∀ T : Set Cantor, T.Finite → ∃ y ∈ V, y ∈ A i ∧ y ∉ T
  banked : ∀ i y, y ∈ A i → ∃ m x, B.point m x = y

variable {ι : Type*} {U : ℕ → Set ValueList} {B : ActualThreeColumnBank U}
variable (D : Roster (ι := ι) B)

abbrev Collared (B : ActualThreeColumnBank U) :=
  {p : CollapseCondition Cantor // ∀ i : Fin p.width, ∃ m x, B.point m x = p.read i}

namespace Roster

def NewPlaced (p q : CollapseCondition Cantor) : Prop :=
  ∀ i : Fin q.width, p.width ≤ i.val → q.read i ∈ D.A (D.σ i.val)

theorem placed_trans {p q t : CollapseCondition Cantor} (htq : t ≤ q)
    (hpq : D.NewPlaced p q) (hqt : D.NewPlaced q t) : D.NewPlaced p t := by
  intro i hi
  by_cases h : i.val < q.width
  · obtain ⟨u,e⟩ := CollapseCondition.old_slot htq i.val h
    have eq : t.read i = q.read ⟨i.val,h⟩ := e
    rw [eq]
    exact hpq ⟨i.val,h⟩ hi
  · exact hqt i (Nat.le_of_not_gt h)

structure StepSpec (j : ℕ) (p q : Collared B) : Prop where
  below : q.val ≤ p.val
  longer : p.val.width < q.val.width
  placed : D.NewPlaced p.val q.val
  meets : ∀ z : ValueList, actualPrefixRead q.val z → z ∈ U j

theorem step_exists (j : ℕ) (p : Collared B) :
    ∃ q : Collared B, D.StepSpec j p q := by
  obtain ⟨q,hq,wq,cq,pl⟩ := extend_stock_boxes B D.A D.σ D.fresh D.banked
    p.val p.property (fun _ => univ) (fun _ => ⟨isOpen_univ,univ_nonempty⟩) 1
  obtain ⟨t,ht,ct,put,hit⟩ := extend_marked_test B D.A D.σ D.fresh D.banked q cq j
  have wb : q.width ≤ t.width := (ht : CollapseCondition.EndExtends t q).1
  exact ⟨⟨t,ct⟩, ⟨ht.trans hq,(by change p.val.width < t.width; omega), D.placed_trans ht (fun i n => (pl i n).1) put,hit⟩⟩

noncomputable def next (j : ℕ) (p : Collared B) : Collared B :=
  Classical.choose (D.step_exists j p)

theorem next_spec (j : ℕ) (p : Collared B) : D.StepSpec j p (D.next j p) :=
  Classical.choose_spec (D.step_exists j p)

structure Engine where
  advance : ℕ → Collared B → Collared B
  correct : ∀ j p, D.StepSpec j p (advance j p)

namespace Engine

variable {D} (E : D.Engine)

noncomputable def run (p : Collared B) : ℕ → Collared B
  | 0 => p
  | n+1 => E.advance n (run p n)

theorem run_mono (p : Collared B) :
    Antitone (fun n : ℕ => (E.run p n).val) := by
  apply antitone_nat_of_succ_le
  intro n
  exact (E.correct n (E.run p n)).below

theorem run_width (p : Collared B) (n : ℕ) : n ≤ (E.run p n).val.width := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h := (E.correct n (E.run p n)).longer
    change (E.run p n).val.width < (E.run p (n+1)).val.width at h
    omega

theorem run_placed (p : Collared B) (n : ℕ) : D.NewPlaced p.val (E.run p n).val := by
  induction n with
  | zero => intro i hi; exact (not_le_of_gt i.isLt hi).elim
  | succ n ih =>
    have h := E.correct n (E.run p n)
    exact D.placed_trans h.below ih h.placed

noncomputable def limit (p : Collared B) : ValueList :=
  fun i => (E.run p (i+1)).val.read ⟨i, E.run_width p (i+1)⟩

theorem limit_reads (p : Collared B) (n : ℕ) : actualPrefixRead (E.run p n).val (E.limit p) := by
  intro i
  let k := max n (i.val+1)
  have hn : n ≤ k := le_max_left _ _
  have hi : i.val+1 ≤ k := le_max_right _ _
  obtain ⟨wk,e₁⟩ := CollapseCondition.old_slot (E.run_mono p hn) i.val i.isLt
  obtain ⟨wk',e₂⟩ := CollapseCondition.old_slot (E.run_mono p hi) i.val (E.run_width p (i.val+1))
  exact e₂.symm.trans e₁

theorem limit_injective (p : Collared B) : Injective (E.limit p) := by
  intro i j h
  let n := (max i j)+1
  have ni : i < (E.run p n).val.width := lt_of_lt_of_le
    (Nat.lt_succ_of_le (le_max_left _ _)) (E.run_width p n)
  have nj : j < (E.run p n).val.width := lt_of_lt_of_le
    (Nat.lt_succ_of_le (le_max_right _ _)) (E.run_width p n)
  have eq : (E.run p n).val.read ⟨i,ni⟩ = (E.run p n).val.read ⟨j,nj⟩ :=
    (E.limit_reads p n ⟨i,ni⟩).symm.trans (h.trans (E.limit_reads p n ⟨j,nj⟩))
  exact congrArg Fin.val ((E.run p n).val.faithful eq)

theorem limit_test (p : Collared B) (j : ℕ) : E.limit p ∈ U j :=
  (E.correct j (E.run p j)).meets _ (E.limit_reads p (j+1))

theorem limit_placed (p : Collared B) (i : ℕ) (hi : p.val.width ≤ i) :
    E.limit p i ∈ D.A (D.σ i) :=
  E.run_placed p (i+1) ⟨i,E.run_width p (i+1)⟩ hi

end Engine
end Roster

def actualColumns {α : Type*} (r : ℕ) (S : α → Set Cantor)
    (A : ι → Set α) (hA : ∀ i, A i ∈ range (meetColumn S)) (σ : ℕ → ι) :
    Roster (ι := ι) B where
  A i := columnSupply B r S (A i)
  σ := σ
  fresh := fun i _ hv hn _ ht => columnSupply_fresh B r S (hA i) hv hn ht
  banked := fun _ _ hy => columnSupply_collar B r S hy

/-- One internally sequential ordinary marked array hits every original
dense open test, with all subsequent points in their true scheduled
columns. This does not yet assert enumeration onto each column. -/
theorem countable_marked_column_fusion {α : Type*}
    (r : ℕ) (S : α → Set Cantor) (A : ι → Set α)
    (hA : ∀ i, A i ∈ range (meetColumn S)) (σ : ℕ → ι)
    (p : Collared B) :
    ∃ z : ValueList, Injective z ∧ actualPrefixRead p.val z ∧
      (∀ i, p.val.width ≤ i → z i ∈ columnSupply B r S (A (σ i))) ∧
      ∀ j, z ∈ U j := by
  let D := actualColumns (B := B) r S A hA σ
  let E : D.Engine := ⟨D.next,D.next_spec⟩
  exact ⟨E.limit p,E.limit_injective p,E.limit_reads p 0,
    E.limit_placed p,E.limit_test p⟩

end IU311MarkedBank

#print axioms IU311MarkedBank.countable_marked_column_fusion
namespace IU311MarkedBank.Roster

open Set Function
open InvariantsUniversality.GregoryFragment InvariantsUniversality.GregoryCollapse
open scoped Classical Topology

variable {ι : Type*} {U : ℕ → Set ValueList} {B : ActualThreeColumnBank U}
variable (D : IU311MarkedBank.Roster (ι := ι) B)

def Hit (p : CollapseCondition Cantor) (i : ι) (a : Cantor) : Prop :=
  ∃ j : Fin p.width, D.σ j.val = i ∧ p.read j = a

theorem hit_mono {p q : CollapseCondition Cantor} (h : q ≤ p)
    {i : ι} {a : Cantor} (ha : D.Hit p i a) : D.Hit q i a := by
  obtain ⟨j,jc,ja⟩ := ha
  obtain ⟨n,e⟩ := CollapseCondition.old_slot h j.val j.isLt
  exact ⟨⟨j.val,n⟩,jc,e.trans ja⟩

theorem extend_for_request
    (apart : ∀ i k, i ≠ k → Disjoint (D.A i) (D.A k))
    (often : ∀ i n, ∃ k, n ≤ k ∧ D.σ k = i)
    (p₀ : CollapseCondition Cantor)
    (mark : ∀ k : Fin p₀.width, ∀ i, p₀.read k ∉ D.A i)
    (p : Collared B) (h₀ : p.val ≤ p₀) (hpl : D.NewPlaced p₀ p.val)
    (i : ι) (a : Cantor) (ha : a ∈ D.A i) :
    ∃ q : Collared B, q.val ≤ p.val ∧ D.NewPlaced p.val q.val ∧ D.Hit q.val i a := by
  by_cases h : a ∈ range p.val.read
  · obtain ⟨k,e⟩ := h
    have hk : p₀.width ≤ k.val := by
      by_contra n
      have lt : k.val < p₀.width := Nat.lt_of_not_ge n
      obtain ⟨_,eq⟩ := CollapseCondition.old_slot h₀ k.val lt
      exact mark ⟨k.val,lt⟩ i ((eq.symm.trans e) ▸ ha)
    have mem := hpl k hk
    have c : D.σ k.val = i := by
      by_contra n
      exact (Set.disjoint_left.mp (apart _ _ n)) mem (e ▸ ha)
    exact ⟨p,le_rfl,fun j hj => (not_le_of_gt j.isLt hj).elim,⟨k,c,e⟩⟩
  · obtain ⟨k,hk,ck⟩ := often i p.val.width
    let box (_ : ℕ) : Set Cantor := {a}ᶜ
    have bx (k : ℕ) : IsOpen (box k) ∧ (box k).Nonempty := by
      refine ⟨isClosed_singleton.isOpen_compl,?_⟩
      obtain ⟨y,hy⟩ := exists_ne a
      exact ⟨y,hy⟩
    obtain ⟨q,hq,wq,cq,qp⟩ := extend_stock_boxes B D.A D.σ D.fresh D.banked
      p.val p.property box bx (k-p.val.width)
    have w : q.width = k := by omega
    have new : a ∉ range q.read := by
      rintro ⟨j,rj⟩
      by_cases hj : j.val < p.val.width
      · obtain ⟨_,e⟩ := CollapseCondition.old_slot hq j.val hj
        exact h ⟨⟨j.val,hj⟩, e.symm.trans rj⟩
      · exact (qp j (Nat.le_of_not_gt hj)).2 rj
    let t := q.snoc a new
    have ht : t ≤ q := q.snoc_le a new
    have atLast : t.read (Fin.last q.width) = a := q.snoc_new_slot a new
    have cls : D.σ q.width = i := w.symm ▸ ck
    have slots (j : Fin t.width) : j.val < q.width ∨ j = Fin.last q.width := by
      by_cases hj : j.val < q.width
      · exact Or.inl hj
      · refine Or.inr (Fin.ext ?_)
        have bound := j.isLt
        change j.val < q.width+1 at bound
        change j.val = q.width
        omega
    have ct (j : Fin t.width) : ∃ m x, B.point m x = t.read j := by
      rcases slots j with hj|rfl
      · obtain ⟨_,e⟩ := CollapseCondition.old_slot ht j.val hj
        have ee : t.read j = q.read ⟨j.val,hj⟩ := e
        rw [ee]
        exact cq ⟨j.val,hj⟩
      · rw [atLast]
        exact D.banked i a ha
    refine ⟨⟨t,ct⟩,ht.trans hq,?_,⟨Fin.last q.width,cls,atLast⟩⟩
    intro j hj
    rcases slots j with small|rfl
    · obtain ⟨_,e⟩ := CollapseCondition.old_slot ht j.val small
      have ee : t.read j = q.read ⟨j.val,small⟩ := e
      rw [ee]
      exact (qp ⟨j.val,small⟩ hj).1
    · change t.read (Fin.last q.width) ∈ D.A (D.σ q.width)
      rwa [atLast,cls]

end IU311MarkedBank.Roster

#print axioms IU311MarkedBank.Roster.extend_for_request
namespace IU311MarkedBank.Roster

open Set Function
open InvariantsUniversality.GregoryFragment InvariantsUniversality.GregoryCollapse
open scoped Classical Topology

variable {ι : Type*} {U : ℕ → Set ValueList} {B : ActualThreeColumnBank U}
variable (D : IU311MarkedBank.Roster (ι := ι) B)

abbrev Request := Σ i : ι, {a : Cantor // a ∈ D.A i}

def ValidAfter (p₀ p : Collared B) : Prop :=
  p.val ≤ p₀.val ∧ D.NewPlaced p₀.val p.val

theorem requested_control (p₀ : Collared B)
    (mark : ∀ k : Fin p₀.val.width, ∀ i, p₀.val.read k ∉ D.A i)
    (apart : ∀ i k, i ≠ k → Disjoint (D.A i) (D.A k))
    (often : ∀ i n, ∃ k, n ≤ k ∧ D.σ k = i)
    (req : ℕ → Option D.Request) (j : ℕ) (p : Collared B) :
    ∃ q : Collared B, D.StepSpec j p q ∧
      (D.ValidAfter p₀ p → ∀ a : D.Request, req j = some a → D.Hit q.val a.1 a.2.val) := by
  classical
  by_cases good : D.ValidAfter p₀ p
  · cases req j with
    | none =>
      exact ⟨D.next j p, D.next_spec j p, fun _ _ t => by cases t⟩
    | some a =>
      obtain ⟨q,qp,hpq,hq⟩ := D.extend_for_request apart often p₀.val mark p good.1 good.2
        a.1 a.2.val a.2.property
      let t := D.next j q
      have step := D.next_spec j q
      have wb : p.val.width ≤ q.val.width := (qp : CollapseCondition.EndExtends q.val p.val).1
      refine ⟨t, ⟨step.below.trans qp,lt_of_le_of_lt wb step.longer,
        D.placed_trans step.below hpq step.placed,step.meets⟩,?_⟩
      intro _ b hb
      have same : a = b := Option.some.inj hb
      subst b
      exact D.hit_mono step.below hq
  · exact ⟨D.next j p,D.next_spec j p,fun h => (good h).elim⟩

/-- Demand insertions and dense-open tests are interleaved in one chain;
an initial reserved marker is kept unchanged. -/
theorem enumerate_requests (p₀ : Collared B)
    (mark : ∀ k : Fin p₀.val.width, ∀ i, p₀.val.read k ∉ D.A i)
    (apart : ∀ i k, i ≠ k → Disjoint (D.A i) (D.A k))
    (often : ∀ i n, ∃ k, n ≤ k ∧ D.σ k = i)
    (req : ℕ → Option D.Request) :
    ∃ z : ValueList, Injective z ∧ actualPrefixRead p₀.val z ∧
      (∀ i, p₀.val.width ≤ i → z i ∈ D.A (D.σ i)) ∧
      (∀ j, z ∈ U j) ∧
      ∀ j (a : D.Request), req j = some a →
        ∃ k, p₀.val.width ≤ k ∧ D.σ k = a.1 ∧ z k = a.2.val := by
  have witness := D.requested_control p₀ mark apart often req
  let E : D.Engine := ⟨fun j p => Classical.choose (witness j p),
    fun j p => (Classical.choose_spec (witness j p)).1⟩
  refine ⟨E.limit p₀,E.limit_injective p₀,E.limit_reads p₀ 0,
    E.limit_placed p₀,E.limit_test p₀,?_⟩
  intro j a ha
  have v : D.ValidAfter p₀ (E.run p₀ j) :=
    ⟨E.run_mono p₀ (Nat.zero_le j), E.run_placed p₀ j⟩
  have hit : D.Hit (E.run p₀ (j+1)).val a.1 a.2.val :=
    (Classical.choose_spec (witness j (E.run p₀ j))).2 v a ha
  obtain ⟨k,ks,kr⟩ := hit
  have kw : p₀.val.width ≤ k.val := by
    by_contra n
    have lt : k.val < p₀.val.width := Nat.lt_of_not_ge n
    have below : (E.run p₀ (j+1)).val ≤ p₀.val := E.run_mono p₀ (Nat.zero_le _)
    obtain ⟨_,e⟩ := CollapseCondition.old_slot below k.val lt
    exact mark ⟨k.val,lt⟩ a.1 ((e.symm.trans kr) ▸ a.2.property)
  exact ⟨k.val,kw,ks,(E.limit_reads p₀ (j+1) k).trans kr⟩

theorem enumerate_ranges [Countable ι] (p₀ : Collared B)
    (mark : ∀ k : Fin p₀.val.width, ∀ i, p₀.val.read k ∉ D.A i)
    (apart : ∀ i k, i ≠ k → Disjoint (D.A i) (D.A k))
    (often : ∀ i n, ∃ k, n ≤ k ∧ D.σ k = i)
    (count : ∀ i, (D.A i).Countable) :
    ∃ z : ValueList, Injective z ∧ actualPrefixRead p₀.val z ∧
      (∀ j, z ∈ U j) ∧
      ∀ i, z '' {k | p₀.val.width ≤ k ∧ D.σ k = i} = D.A i := by
  let cnt (i : ι) : Countable ↥(D.A i) := count i
  let enc : Encodable D.Request := Encodable.ofCountable _
  let req : ℕ → Option D.Request := Encodable.decode
  obtain ⟨z,iz,bz,pz,gz,rz⟩ := D.enumerate_requests p₀ mark apart often req
  refine ⟨z,iz,bz,gz,fun i => Set.ext fun y => ?_⟩
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact hk.2 ▸ pz k hk.1
  · intro hv
    let a : D.Request := ⟨i,⟨y,hv⟩⟩
    obtain ⟨k,kw,ks,kv⟩ := rz (Encodable.encode a) a (Encodable.encodek a)
    exact ⟨k,⟨kw,ks⟩,kv⟩

end IU311MarkedBank.Roster

namespace IU311MarkedBank

theorem columnSupply_countable {α : Type*} {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    (r : ℕ) (S : α → Set Cantor) (hs : ∀ a, (S a).Countable) {A : Set α}
    (hA : A.Nonempty) : (columnSupply B r S A).Countable := by
  obtain ⟨a,ha⟩ := hA
  apply (stock_countable (remaining B r) (hs a)).mono
  rintro y ⟨F,eq,hy⟩
  have h : a ∈ meetColumn S F := eq.symm ▸ ha
  exact ⟨F,h,hy⟩

/-- The reserved marker and every occupied proper or full meet-column are
read on the same physical array. Each column's range is exact. -/
theorem actual_marked_enumeration {α ι : Type*} [Countable ι] {U : ℕ → Set ValueList}
    (B : ActualThreeColumnBank U) (r : ℕ) (S : α → Set Cantor)
    (hS : ∀ a, (S a).Countable)
    (A : ι → Set α) (hA : ∀ i, A i ∈ range (meetColumn S)) (nonempty : ∀ i, (A i).Nonempty)
    (dist : Injective A) (σ : ℕ → ι) (often : ∀ i n, ∃ k, n ≤ k ∧ σ k = i)
    (p₀ : Collared B) (marks : ∀ k : Fin p₀.val.width, p₀.val.read k ∈ range (B.point r)) :
    ∃ z : ValueList, Injective z ∧ actualPrefixRead p₀.val z ∧ (∀ j, z ∈ U j) ∧
      ∀ i, z '' {k | p₀.val.width ≤ k ∧ σ k = i} = columnSupply B r S (A i) := by
  let D := actualColumns (B := B) r S A hA σ
  refine D.enumerate_ranges p₀ ?_ ?_ often (fun i => columnSupply_countable B r S hS (nonempty i))
  · intro k i h
    obtain ⟨F,_,q,e⟩ := h
    obtain ⟨x,xr⟩ := marks k
    have h : (skip r q,code F) = (r,x) := B.independent (e.trans xr.symm)
    exact skip_ne _ _ (Prod.mk.inj h).1
  · intro i k ne
    exact columnSupply_disjoint B r S (fun h => ne (dist h))

end IU311MarkedBank

#print axioms IU311MarkedBank.Roster.enumerate_ranges
#print axioms IU311MarkedBank.actual_marked_enumeration
