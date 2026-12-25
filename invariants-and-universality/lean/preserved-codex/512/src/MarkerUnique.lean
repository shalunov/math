import NaturalModels

/-! Marker, Proposition 2.4. The uniqueness part of the homogeneous model
argument used at step one in Independent-Classes.tex, lines 126–128. -/

open FirstOrder
open scoped FirstOrder

namespace IU.Ch5.Marker

variable {L : Language.{0,0}} {T : L.Theory}

/-- The two finite tuples have the same complete type over the empty set. -/
def SameTuple (a b : NatModel T) {n : ℕ} (x y : Fin n → ℕ) :=
  ∀ φ, a.truth n φ x ↔ b.truth n φ y

/-- A matching of tuples can be extended by one point on the left. -/
def Extends (a b : NatModel T) :=
  ∀ (n : ℕ) (x y : Fin n → ℕ), SameTuple a b x y → ∀ z : ℕ,
    ∃ w : ℕ, SameTuple a b (Fin.cons z x) (Fin.cons w y)

variable {a b : NatModel T}

private theorem truth_eq (a : NatModel T) {n : ℕ} (x : Fin n → ℕ) (i j : Fin n) :
    a.truth n ((Language.Term.var i).equal (Language.Term.var j)) x ↔ x i = x j := by
  let := a.str
  exact Language.Formula.realize_equal

private theorem truth_relabel (a : NatModel T) {n m : ℕ} (x : Fin n → ℕ)
    (φ : L.Formula (Fin m)) (r : Fin m → Fin n) :
    a.truth n (φ.relabel r) x ↔ a.truth m φ (x ∘ r) := by
  let := a.str
  exact Language.Formula.realize_relabel

private structure Stage (a b : NatModel T) where
  n : ℕ
  x : Fin n → ℕ
  y : Fin n → ℕ
  same : SameTuple a b x y

private def graph (p : Stage a b) : Set (ℕ × ℕ) :=
  {z | ∃ j, p.x j = z.1 ∧ p.y j = z.2}

/-- Equalities are among the tested formulas, including when an entry
requested in a later round already occurred. -/
private theorem coherent (p : Stage a b) {s t u v : ℕ}
    (h : (s,t) ∈ graph p) (k : (u,v) ∈ graph p) : s = u ↔ t = v := by
  obtain ⟨i,hi,hi'⟩ := h
  obtain ⟨j,hj,hj'⟩ := k
  have eq : p.x i = p.x j ↔ p.y i = p.y j :=
    (truth_eq a p.x i j).symm.trans ((p.same _).trans (truth_eq b p.y i j))
  rw [hi,hj,hi',hj'] at eq
  exact eq

/-- One round extends first on the left and then on the right. -/
private theorem next_stage (ab : Extends a b) (ba : Extends b a)
    (k : ℕ) (p : Stage a b) :
    ∃ q : Stage a b, graph p ⊆ graph q ∧
      (∃ t, (k,t) ∈ graph q) ∧ (∃ s, (s,k) ∈ graph q) := by
  obtain ⟨t,ht⟩ := ab _ p.x p.y p.same k
  obtain ⟨s,hs⟩ := ba _ _ _ (fun φ => (ht φ).symm) k
  let q : Stage a b := ⟨p.n + 2, Fin.cons s (Fin.cons k p.x),
    Fin.cons k (Fin.cons t p.y), fun φ => (hs φ).symm⟩
  refine ⟨q, ?_, ⟨t, (0 : Fin (p.n+1)).succ, ?_⟩, ⟨s, 0, ?_⟩⟩
  · rintro z ⟨i, hi, hj⟩
    exact ⟨i.succ.succ, by simpa [q] using hi, by simpa [q] using hj⟩
  · simp [q]
  · simp [q]

/-- The union of the finite matchings is a bijection. Any tuple lies in a
single stage, which verifies every formula on the tuple at once. -/
theorem unique {a b : NatModel T} (base : SameTuple a b (n:=0) Fin.elim0 Fin.elim0)
    (ab : Extends a b) (ba : Extends b a) : NatIso a b := by
  classical
  choose step hstep using next_stage ab ba
  let seq : ℕ → Stage a b := Nat.rec ⟨0, Fin.elim0, Fin.elim0, base⟩ step
  have mono : Monotone (fun k => graph (seq k)) :=
    monotone_nat_of_le_succ fun k => (hstep k (seq k)).1
  let R (s t : ℕ) := ∃ k, (s,t) ∈ graph (seq k)
  have compat {s t u v : ℕ} (h : R s t) (k : R u v) : s = u ↔ t = v := by
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := k
    exact coherent (seq (max i j)) (mono (le_max_left i j) hi) (mono (le_max_right i j) hj)
  have total (k : ℕ) : ∃ t, R k t := by
    obtain ⟨t, ht⟩ := (hstep k (seq k)).2.1
    exact ⟨t, k+1, ht⟩
  choose f hf using total
  have bij : Function.Bijective f := by
    constructor
    · exact fun i j => (compat (hf i) (hf j)).mpr
    · intro j
      obtain ⟨i, hi⟩ := (hstep j (seq j)).2.2
      exact ⟨i, (compat (hf i) (show R i j from ⟨j+1, hi⟩)).mp rfl⟩
  refine (natural_iso a b).mpr ⟨Equiv.ofBijective f bij, ?_⟩
  intro n φ x
  choose k hk using fun i => hf (x i)
  obtain ⟨l, hl⟩ := (Set.finite_range k).bddAbove
  have pairs (i : Fin n) : (x i, f (x i)) ∈ graph (seq l) :=
    mono (hl (Set.mem_range_self i)) (hk i)
  choose r hr using pairs
  have left : (seq l).x ∘ r = x := funext fun i => (hr i).1
  have right : (seq l).y ∘ r = f ∘ x := funext fun i => (hr i).2
  have h := (seq l).same (φ.relabel r)
  rw [truth_relabel, truth_relabel, left, right] at h
  exact h

end IU.Ch5.Marker

#print axioms IU.Ch5.Marker.unique
