import IUPrimeExtensionStructureStability

open Set Function Filter MeasureTheory Ordinal Order Topology
open scoped Classical Topology

namespace InvariantsUniversality.PrimeExtension

private abbrev emptyStructureTuple : NatTuple 0 := Fin.elim0

/-- Stabilization is on all pairs of finite tuples in the same two actual tapes.
One back-and-forth rank at the empty tuple alone is not sufficient. -/
def structureTupleStable (a : CountableRank) (M N : StructureTape) : Prop :=
  ∀ (k : ℕ) (u v : NatTuple k), backForth a.val M u N v →
    backForth (Order.succ a.val) M u N v

private abbrev StablePrefixState (a : CountableRank) (M N : StructureTape) (k : ℕ) :=
  {p : NatTuple k × NatTuple k // backForth a.val M p.1 N p.2}

private theorem stablePrefix_next_pair {a : CountableRank} {M N : StructureTape}
    (h : structureTupleStable a M N) {k : ℕ} (p : StablePrefixState a M N k) :
    ∃ q : ℕ × ℕ,
      (if k % 2 = 0 then q.1 = k / 2 else q.2 = k / 2) ∧
      backForth a.val M (appendNat p.val.1 q.1) N (appendNat p.val.2 q.2) := by
  have hs := backForth_step (h k p.val.1 p.val.2 p.property)
  by_cases he : k % 2 = 0
  · obtain ⟨y, hy⟩ := hs.1 (k / 2)
    exact ⟨(k / 2, y), by simp only [he, if_true], hy⟩
  · obtain ⟨x, hx⟩ := hs.2 (k / 2)
    exact ⟨(x, k / 2), by simp only [he, if_false], hx⟩

private noncomputable def stablePrefix_next {a : CountableRank} {M N : StructureTape}
    (h : structureTupleStable a M N) {k : ℕ} (p : StablePrefixState a M N k) :
    StablePrefixState a M N (k + 1) :=
  let q := Classical.choose (stablePrefix_next_pair h p)
  ⟨(appendNat p.val.1 q.1, appendNat p.val.2 q.2),
    (Classical.choose_spec (stablePrefix_next_pair h p)).2⟩

private noncomputable def stablePrefix {a : CountableRank} {M N : StructureTape}
    (h : structureTupleStable a M N)
    (root : backForth a.val M emptyStructureTuple N emptyStructureTuple) :
    (k : ℕ) → StablePrefixState a M N k :=
  Nat.rec ⟨(emptyStructureTuple, emptyStructureTuple), root⟩
    (fun _ p => stablePrefix_next h p)

private def stablePrefix_row {a : CountableRank} {M N : StructureTape} {k : ℕ}
    (p : StablePrefixState a M N k) (i : Fin k) : ℕ × ℕ := (p.val.1 i, p.val.2 i)

private theorem stablePrefix_row_cast {a : CountableRank} {M N : StructureTape}
    (h : structureTupleStable a M N)
    (root : backForth a.val M emptyStructureTuple N emptyStructureTuple)
    {k l : ℕ} (hkl : k ≤ l) (i : Fin k) :
    stablePrefix_row (stablePrefix h root l) (Fin.castLE hkl i) =
      stablePrefix_row (stablePrefix h root k) i := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    let j : Fin n := Fin.castLE hn i
    have hj : Fin.castLE (Nat.le_succ_of_le hn) i = j.castSucc := rfl
    rw [hj]
    have hs : stablePrefix_row (stablePrefix h root (n + 1)) j.castSucc =
        stablePrefix_row (stablePrefix h root n) j := by
      change stablePrefix_row (stablePrefix_next h (stablePrefix h root n)) j.castSucc =
        stablePrefix_row (stablePrefix h root n) j
      simp only [stablePrefix_next, stablePrefix_row, appendNat_castSucc]
    exact hs.trans ih

private theorem stablePrefix_row_last {a : CountableRank} {M N : StructureTape}
    (h : structureTupleStable a M N)
    (root : backForth a.val M emptyStructureTuple N emptyStructureTuple) (k : ℕ) :
    let q := stablePrefix_row (stablePrefix h root (k + 1)) (Fin.last k)
    if k % 2 = 0 then q.1 = k / 2 else q.2 = k / 2 := by
  have hp := (Classical.choose_spec (stablePrefix_next_pair h (stablePrefix h root k))).1
  change (let q := stablePrefix_row (stablePrefix_next h (stablePrefix h root k)) (Fin.last k)
    if k % 2 = 0 then q.1 = k / 2 else q.2 = k / 2)
  simpa only [stablePrefix_next, stablePrefix_row, appendNat_last] using hp

/-- At a stable pair, the empty-tuple test of that exact countable rank
already yields a genuine bijective structure isomorphism. -/
theorem structureIso_of_stable_emptyBackForth {a : CountableRank} {M N : StructureTape}
    (h : structureTupleStable a M N)
    (root : backForth a.val M emptyStructureTuple N emptyStructureTuple) :
    structureIso M N := by
  let R (x y : ℕ) := ∃ (k : ℕ) (i : Fin k),
    stablePrefix_row (stablePrefix h root k) i = (x,y)
  have graph {x y x' y' : ℕ} (p : R x y) (q : R x' y') : x = x' ↔ y = y' := by
    obtain ⟨k,i,hi⟩ := p
    obtain ⟨l,j,hj⟩ := q
    let s := stablePrefix h root (max k l)
    let i' : Fin (max k l) := Fin.castLE (le_max_left k l) i
    let j' : Fin (max k l) := Fin.castLE (le_max_right k l) j
    have ei : stablePrefix_row s i' = (x,y) :=
      (stablePrefix_row_cast h root (le_max_left k l) i).trans hi
    have ej : stablePrefix_row s j' = (x',y') :=
      (stablePrefix_row_cast h root (le_max_right k l) j).trans hj
    have ha := (backForth_atom s.property).1 i' j'
    have left_i : s.val.1 i' = x := congrArg Prod.fst ei
    have left_j : s.val.1 j' = x' := congrArg Prod.fst ej
    have right_i : s.val.2 i' = y := congrArg Prod.snd ei
    have right_j : s.val.2 j' = y' := congrArg Prod.snd ej
    simpa only [left_i, left_j, right_i, right_j] using ha
  have left (x : ℕ) : ∃ y, R x y := by
    let p := stablePrefix_row (stablePrefix h root (2 * x + 1)) (Fin.last (2 * x))
    have hp : p.1 = x := by
      have q := stablePrefix_row_last h root (2 * x)
      change (if (2 * x) % 2 = 0 then p.1 = (2 * x) / 2 else p.2 = (2 * x) / 2) at q
      rwa [ite_eq_left (by omega : (2 * x) % 2 = 0), show (2 * x) / 2 = x by omega] at q
    exact ⟨p.2, 2 * x + 1, Fin.last (2 * x), Prod.ext hp rfl⟩
  have right (y : ℕ) : ∃ x, R x y := by
    let p := stablePrefix_row (stablePrefix h root (2 * y + 1 + 1)) (Fin.last (2 * y + 1))
    have hp : p.2 = y := by
      have q := stablePrefix_row_last h root (2 * y + 1)
      change (if (2 * y + 1) % 2 = 0 then p.1 = (2 * y + 1) / 2
        else p.2 = (2 * y + 1) / 2) at q
      rwa [ite_eq_right (by omega : (2 * y + 1) % 2 ≠ 0),
        show (2 * y + 1) / 2 = y by omega] at q
    exact ⟨p.1, 2 * y + 1 + 1, Fin.last (2 * y + 1), Prod.ext rfl hp⟩
  let g (x : ℕ) := Classical.choose (left x)
  have hg (x : ℕ) : R x (g x) := Classical.choose_spec (left x)
  have hj : Bijective g := by
    refine ⟨fun x x' e => (graph (hg x) (hg x')).mpr e, ?_⟩
    intro y
    obtain ⟨x,hx⟩ := right y
    exact ⟨x,(graph (hg x) hx).mp rfl⟩
  let e : ℕ ≃ ℕ := Equiv.ofBijective g hj
  refine ⟨e, ?_⟩
  intro n z u
  have rows (i : Fin n) : ∃ (k : ℕ) (j : Fin k),
      stablePrefix_row (stablePrefix h root k) j = (u i,e (u i)) :=
    hg (u i)
  choose k ix hi using rows
  let K := Finset.univ.sup k
  let w (i : Fin n) : Fin K := Fin.castLE (Finset.le_sup (f := k) (Finset.mem_univ i)) (ix i)
  let s := stablePrefix h root K
  have hrow (i : Fin n) : stablePrefix_row s (w i) = (u i,e (u i)) :=
    (stablePrefix_row_cast h root _ (ix i)).trans (hi i)
  have hleft : s.val.1 ∘ w = u := funext (fun i => congrArg Prod.fst (hrow i))
  have hright : s.val.2 ∘ w = e ∘ u := funext (fun i => congrArg Prod.snd (hrow i))
  have ha := (backForth_atom s.property).2 n z w
  simpa only [hleft,hright] using ha

#print axioms structureIso_of_stable_emptyBackForth

end InvariantsUniversality.PrimeExtension
