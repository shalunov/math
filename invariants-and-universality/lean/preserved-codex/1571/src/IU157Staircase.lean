module
public import IU157Obstruction
public import Mathlib.Data.Finset.Sort

/-! A finite staircase for the converse of Theorem 15.7.1.
The four outer indices allow a single coordinate of an equation to be
changed while its other arguments are held fixed. -/

@[expose] public section
open FirstOrder FirstOrder.Language
universe u v w
namespace IU.Root.Ch17.JointGroups.Boundary.Olive

variable {L : Language.{u,u}} {n : ℕ} {p : Tests L n} {C : Class L}
    {P : Type v} {Q : Type w}

/-- Each group starts with the test at the retained corner. The other
equalities record agreement of finite colors at the auxiliary corners. -/
def Staircase (p : Tests L n) (M : Type u) [L.Structure M]
    (F : Bool → (Fin n → M) → (Fin n → M) → P)
    (G : (Fin n → M) → (Fin n → M) → (Fin n → M) → Q)
    (a b b' c c' d d' x y : Fin n → M) : Prop :=
  (p.pair M false a b ∧ F false a b = F false a b') ∧
  (p.pair M true b' c ∧ F true b' c = F true b c' ∧ F true b' c = F true b' c') ∧
  (p.pair M true b d ∧ F true b d = F true b' d' ∧ F true b d = F true b d') ∧
  (p.triple M a c d ∧ G a c d = G a c y ∧ G a c d = G a c' y ∧
    G a c d = G a x d ∧ G a c d = G a x d') ∧
  (p.pair M false a c ∧ F false a c = F false a c') ∧
  (p.pair M false a d ∧ F false a d = F false a d') ∧
  (p.pair M false c d ∧ F false c d = F false c y ∧ F false c d = F false c' y ∧
    F false c d = F false x d ∧ F false c d = F false x d')


private theorem sameColor {A : Type v} [Fintype A] (k : ℕ)
    (f : Fin (Fintype.card A * k + 1) → A) :
    ∃ (e : Fin k ↪o Fin (Fintype.card A * k + 1)) (a : A), ∀ i, f (e i) = a := by
  classical
  let I := Fin (Fintype.card A * k + 1)
  let s (a : A) := Finset.univ.filter (fun i : I => f i = a)
  have he : ∃ a, k ≤ (s a).card := by
    by_contra hx
    have hl (t : Finset A) : ∑ a ∈ t, (s a).card ≤ t.card * k := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
        exact Nat.add_le_add ih (Nat.le_of_lt (lt_of_not_ge (fun h => hx ⟨a,h⟩)))
    have hr : (Finset.univ : Finset I).card = ∑ a : A, (s a).card :=
      Finset.card_eq_sum_card_fiberwise (f := f) (fun _ _ => Finset.mem_univ _)
    have h := hr.trans_le (hl Finset.univ)
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin] at h
    exact Nat.not_succ_le_self _ h
  obtain ⟨a,ha⟩ := he
  exact ⟨(s a).orderEmbOfCardLe ha, a, fun i =>
    (Finset.mem_filter.mp ((s a).orderEmbOfCardLe_mem ha i)).2⟩

/-- Greedily thin the tail after each chosen vertex. -/
private theorem rowColors (A : Type v) [Fintype A] (k : ℕ) :
    ∃ N : ℕ, ∀ f : Fin N → Fin N → A,
      ∃ (e : Fin k → Fin N) (c : Fin k → A), StrictMono e ∧
        ∀ i j, i < j → f (e i) (e j) = c i := by
  induction k with
  | zero =>
    exact ⟨0, fun _ => ⟨id, Fin.elim0, strictMono_id, fun i => Fin.elim0 i⟩⟩
  | succ k ih =>
    obtain ⟨N,hN⟩ := ih
    refine ⟨Fintype.card A * N + 1 + 1, ?_⟩
    intro f
    obtain ⟨g,a,ha⟩ := sameColor N (fun i => f 0 i.succ)
    obtain ⟨e,c,he,hc⟩ := hN (fun i j => f (g i).succ (g j).succ)
    refine ⟨Fin.cons 0 (fun i => (g (e i)).succ), Fin.cons a c, ?_, ?_⟩
    · intro i j hij
      cases j using Fin.cases with
      | zero => exact False.elim (Fin.not_lt_zero i hij)
      | succ j =>
        cases i using Fin.cases with
        | zero => exact Fin.succ_pos _
        | succ i => exact Fin.succ_lt_succ_iff.mpr (g.strictMono (he (Fin.succ_lt_succ_iff.mp hij)))
    · intro i j hij
      cases j using Fin.cases with
      | zero => exact False.elim (Fin.not_lt_zero i hij)
      | succ j =>
        cases i using Fin.cases with
        | zero => exact ha (e j)
        | succ i => exact hc i j (Fin.succ_lt_succ_iff.mp hij)

/-- Finite pair Ramsey, in the increasing enumeration form used below. -/
private theorem pairColors (A : Type v) [Finite A] (k : ℕ) :
    ∃ N : ℕ, ∀ f : Fin N → Fin N → A,
      ∃ (e : Fin k → Fin N) (a : A), StrictMono e ∧
        ∀ i j, i < j → f (e i) (e j) = a := by
  let := Fintype.ofFinite A
  obtain ⟨N,hN⟩ := rowColors A (Fintype.card A * k + 1)
  refine ⟨N, ?_⟩
  intro f
  obtain ⟨e,c,he,hc⟩ := hN f
  obtain ⟨g,a,ha⟩ := sameColor k c
  exact ⟨e ∘ g,a,he.comp g.strictMono,
    fun i j hij => (hc _ _ (g.strictMono hij)).trans (ha i)⟩


/-- Before thinning, take the ordered list
`a, b₀, c₀, b₁, c₁, …, d₀, d₁, …`. Row `dⱼ` is zero up to and
including `cⱼ`, then one. Earlier rows put ones at the `b` positions. -/
private theorem Tests.staircaseRows (h : p.FiniteDiagrams C) (N : ℕ) :
    ∃ (M : Type u) (s : L.Structure M), letI := s
      C M s ∧ ∃ (a : Fin n → M) (b c d : Fin N → Fin n → M),
        (∀ i, p.pair M false a (b i)) ∧
        (∀ i, p.pair M false a (c i)) ∧
        (∀ i, p.pair M false a (d i)) ∧
        (∀ i j, i < j → p.pair M true (b i) (c j)) ∧
        (∀ i j, i < j → p.pair M true (b j) (d i)) ∧
        (∀ i j, i < j → p.pair M false (c i) (d j)) ∧
        (∀ i j, i < j → p.triple M a (c i) (d j)) := by
  let I := ULift.{u} (Fin (3 * N + 1))
  let A : I := ⟨⟨0, by omega⟩⟩
  let B (i : Fin N) : I := ⟨⟨2 * i.val + 1, by omega⟩⟩
  let D (i : Fin N) : I := ⟨⟨2 * N + i.val + 1, by omega⟩⟩
  let E (i : Fin N) : I := ⟨⟨2 * i.val + 2, by omega⟩⟩
  let f (t z : I) := if z.down.val ≤ 2 * N then decide (t.down.val % 2 = 1)
    else decide (2 * (z.down.val - 2 * N) < t.down.val)
  obtain ⟨M,s,hM,t,ht⟩ := h (3 * N + 1) f
  have hz (z : I) : f A z = false := by
    dsimp only [f, A]
    split <;> simp
  have hD (i j : Fin N) (hij : i < j) (z : I) (hz : z ≤ E i) : f z (D j) = false := by
    change z.down.val ≤ 2 * i.val + 2 at hz
    dsimp only [f, D]
    rw [ite_eq_right (by omega), decide_eq_false_iff_not]
    omega
  have hAE (i : Fin N) : A < E i := by
    change 0 < 2 * i.val + 2
    omega
  have hED (i j : Fin N) : E i < D j := by
    change 2 * i.val + 2 < 2 * N + j.val + 1
    omega
  refine ⟨M,s,hM,t A,t ∘ B,t ∘ E,t ∘ D,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [← hz (B i)]
    exact ht.1 (show A < B i by change 0 < 2 * i.val + 1; omega)
  · intro i
    rw [← hz (E i)]
    exact ht.1 (hAE i)
  · intro i
    rw [← hz (D i)]
    exact ht.1 ((hAE i).trans (hED i i))
  · intro i j hij
    have he : f (B i) (E j) = true := by
      dsimp only [f, B, E]
      rw [ite_eq_left (by omega), decide_eq_true_eq]
      omega
    rw [← he]
    exact ht.1 (show B i < E j by change 2 * i.val + 1 < 2 * j.val + 2; omega)
  · intro i j hij
    have he : f (B j) (D i) = true := by
      dsimp only [f, B, D]
      rw [ite_eq_right (by omega), decide_eq_true_eq]
      omega
    rw [← he]
    exact ht.1 (show B j < D i by change 2 * j.val + 1 < 2 * N + i.val + 1; omega)
  · intro i j hij
    rw [← hD i j hij (E i) le_rfl]
    exact ht.1 (hED i j)
  · intro i j hij
    exact ht.2 (hAE i) (hED i j) (fun z hz => hD i j hij z hz.2)


/-- The two rectangles and the shared middle triple, with all finite
colors preserved. In the thinned list the indices are
`x = c₀, d' = d₁, b' = b₂, c = c₃, d = d₄, b = b₅, c' = c₆, y = d₇`. -/
theorem Tests.staircase (h : p.FiniteDiagrams C) [Finite P] [Finite Q]
    (F : ∀ (M : Type u) [L.Structure M], Bool → (Fin n → M) → (Fin n → M) → P)
    (G : ∀ (M : Type u) [L.Structure M], (Fin n → M) → (Fin n → M) → (Fin n → M) → Q) :
    ∃ (M : Type u) (s : L.Structure M), letI := s
      C M s ∧ ∃ a b b' c c' d d' x y, Staircase p M (F M) (G M) a b b' c c' d d' x y := by
  obtain ⟨N,hN⟩ := pairColors (P × P × P × P × P × P × Q) 8
  obtain ⟨M,s,hM,a,b,c,d,hab,hac,had,hbc,hbd,hcd,hacd⟩ := Tests.staircaseRows h N
  let f (i j : Fin N) :=
    (F M false a (b i), F M false a (c i), F M false a (d i),
     F M true (b i) (c j), F M true (b j) (d i), F M false (c i) (d j),
     G M a (c i) (d j))
  obtain ⟨e,_,he,hf⟩ := hN f
  have eq (i j k l : Fin 8) (hij : i < j := by decide) (hkl : k < l := by decide) :
      f (e i) (e j) = f (e k) (e l) := (hf i j hij).trans (hf k l hkl).symm
  refine ⟨M,s,hM,a,b (e 5),b (e 2),c (e 3),c (e 6),d (e 4),d (e 1),c (e 0),d (e 7),
    ⟨hab _,congrArg Prod.fst (eq 5 7 2 7)⟩,
    ⟨hbc _ _ (he (by decide : (2 : Fin 8) < 3)),
      congrArg (fun z => z.2.2.2.1) (eq 2 3 5 6),
      congrArg (fun z => z.2.2.2.1) (eq 2 3 2 6)⟩,
    ⟨hbd _ _ (he (by decide : (4 : Fin 8) < 5)),
      congrArg (fun z => z.2.2.2.2.1) (eq 4 5 1 2),
      congrArg (fun z => z.2.2.2.2.1) (eq 4 5 1 5)⟩,
    ⟨hacd _ _ (he (by decide : (3 : Fin 8) < 4)),
      congrArg (fun z => z.2.2.2.2.2.2) (eq 3 4 3 7),
      congrArg (fun z => z.2.2.2.2.2.2) (eq 3 4 6 7),
      congrArg (fun z => z.2.2.2.2.2.2) (eq 3 4 0 4),
      congrArg (fun z => z.2.2.2.2.2.2) (eq 3 4 0 1)⟩,
    ⟨hac _,congrArg (fun z => z.2.1) (eq 3 7 6 7)⟩,
    ⟨had _,congrArg (fun z => z.2.2.1) (eq 4 7 1 7)⟩,
    ⟨hcd _ _ (he (by decide : (3 : Fin 8) < 4)),
      congrArg (fun z => z.2.2.2.2.2.1) (eq 3 4 3 7),
      congrArg (fun z => z.2.2.2.2.2.1) (eq 3 4 6 7),
      congrArg (fun z => z.2.2.2.2.2.1) (eq 3 4 0 4),
      congrArg (fun z => z.2.2.2.2.2.1) (eq 3 4 0 1)⟩⟩

#print axioms Tests.staircase

end IU.Root.Ch17.JointGroups.Boundary.Olive

