/-
Ordinary jump, uniform compilation of partial-oracle queries, and the
effective direct sum of its finite iterates.
-/
import IU42Simulation

set_option autoImplicit false
noncomputable section
namespace IUA42

/-- The fixed part of the program word can depend on the finite algorithm,
but not on its parameter, on the input or on the oracle. -/
def fixed {a : Test} (h : Primrec a) := Classical.choose (compiler h)

theorem fixed_ok {a : Test} (h : Primrec a) : Compiles a (fixed h) :=
  Classical.choose_spec (compiler h)

def probe {a : ApproxFn} (ha : Primrec a) (d : ℕ) : ℕ :=
  Nat.pair (fixed (a := fun z => a (z.1,z.2.2)) (ha.comp (Primrec.fst.pair (Primrec.snd.comp .snd)))) d

theorem probe_pr {a : ApproxFn} (ha : Primrec a) : Primrec (probe ha) :=
  Primrec₂.natPair.comp (.const _) .id

theorem probe_true {a : ApproxFn} (ha : Primrec a) (y : Tape) (d : ℕ) :
    J y (probe ha d) = true ↔ ∃ k v, a (d,pref y k) = some v := by
  rw [J_true]
  exact (fixed_ok (a := fun z => a (z.1,z.2.2))
    (ha.comp (Primrec.fst.pair (Primrec.snd.comp .snd)))).dom y d _

def testOne (z : ℕ × List ℕ) : Option ℕ := if z.2[z.1]? = some 1 then some 0 else none

theorem testOne_pr : Primrec testOne :=
  Primrec.ite (Primrec.eq.comp (Primrec.list_getElem?.comp .snd .fst) (.const (some 1)))
    (.const (some 0)) (.const none)

theorem bitJ (y : Tape) (i : ℕ) : J y (probe testOne_pr i) = y i := by
  rw [Bool.eq_iff_iff, probe_true]
  constructor
  · rintro ⟨k,v,h⟩
    simp only [testOne] at h
    split at h
    next he =>
      have h1 := (track_get y i).sound he
      cases e : y i <;> simp [oracle,e] at h1 ⊢
    next => contradiction
  · intro h
    exact ⟨i+1,0,by simp only [testOne,pref_get y (Nat.lt_succ_self i),h]; rfl⟩

theorem le_J (y : Tape) : Red y (J y) :=
  redBit (((readBit (red_refl (J y))).comp (probe_pr testOne_pr).computableIn).of_eq (bitJ y))

/-- Numerically code a query with program p, mode m and diagonal input k. -/
def simulationTest (z : ℕ × List ℕ) : Option ℕ :=
  let p := z.1.unpair.1
  let m := z.1.unpair.2.unpair.1
  let k := z.1.unpair.2.unpair.2
  sim k k (sub p m z.2)

theorem simulationTest_pr : Primrec simulationTest := by
  have hu : Primrec fun z : ℕ × List ℕ => z.1.unpair := Primrec.unpair.comp .fst
  have hv := Primrec.unpair.comp (Primrec.snd.comp hu)
  have hk := Primrec.snd.comp hv
  exact sim_comp hk hk (sub_comp (Primrec.fst.comp hu) (Primrec.fst.comp hv) .snd)

def query (p m k : ℕ) : ℕ := probe simulationTest_pr (Nat.pair p (Nat.pair m k))

theorem query_pr {α : Type} [Primcodable α] {p m k : α → ℕ}
    (hp : Primrec p) (hm : Primrec m) (hk : Primrec k) :
    Primrec fun z => query (p z) (m z) (k z) :=
  (probe_pr simulationTest_pr).comp (Primrec₂.natPair.comp hp (Primrec₂.natPair.comp hm hk))

theorem query_true (y : Tape) (p m k : ℕ) :
    J y (query p m k) = true ↔ ∃ l v, sim k k (sub p m (pref y l)) = some v := by
  simp only [query,probe_true,simulationTest,Nat.unpair_pair]

theorem Serves.jump {y x : Tape} {p m : ℕ} (h : Serves y p m x) (k : ℕ) :
    J y (query p m k) = J x k := by
  rw [Bool.eq_iff_iff,query_true,J_true,Part.dom_iff_mem]
  exact ⟨fun ⟨_,v,hv⟩ => ⟨v,(h.track k k).sound hv⟩,fun ⟨v,hv⟩ =>
    let ⟨l,hl⟩ := ((h.track k k).full hv).get
    ⟨l,v,hl⟩⟩

def readQuery (z : ℕ × ℕ × List ℕ) := z.2.2[query z.1 0 z.2.1]?

theorem readQuery_pr : Primrec readQuery :=
  Primrec.list_getElem?.comp (Primrec.snd.comp .snd) (query_pr .fst (.const 0) (Primrec.fst.comp .snd))

def raise (p : ℕ) := Nat.pair (fixed readQuery_pr) p
theorem raise_pr : Primrec raise := Primrec₂.natPair.comp (.const _) .id

theorem Reads.step {x y : Tape} {p : ℕ} (h : Reads y p x) : Reads (J y) (raise p) (J x) := by
  have hs : Serves y p 0 x := h
  intro i
  rw [← hs.jump i]
  exact (fixed_ok readQuery_pr).answer (y := J y) (i := i) (d := p)
    (fun k u hu => Part.mem_some_iff.mp ((track_get (J y) (query p 0 i)).sound hu))
    (((track_get (J y) (query p 0 i)).full (Part.mem_some_iff.mpr rfl)).get)

theorem red_J {x y : Tape} (h : Red x y) : Red (J x) (J y) :=
  let ⟨p,hp⟩ := (red_iff x y).mp h
  (red_iff _ _).mpr ⟨raise p,hp.step⟩

def iter (n : ℕ) : Tape → Tape := J^[n]
@[simp] theorem iter_zero (x : Tape) : iter 0 x = x := rfl
@[simp] theorem iter_succ (n : ℕ) (x : Tape) : iter (n+1) x = J (iter n x) :=
  Function.iterate_succ_apply' J n x

def A (x : Tape) (i : ℕ) := iter i.unpair.1 x i.unpair.2
@[simp] theorem A_pair (x : Tape) (n k : ℕ) : A x (Nat.pair n k) = iter n x k := by simp [A]

theorem Reads.iterate {x y : Tape} {p : ℕ} (h : Reads y p x) (n : ℕ) :
    Reads (iter n y) (raise^[n] p) (iter n x) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iter_succ,iter_succ,Function.iterate_succ_apply']; exact ih.step

def reindex (p j k : ℕ) : ℕ := query (raise^[j-1] p) 0 k

theorem reindex_pr (p : ℕ) : Primrec₂ (reindex p) := by
  have hr : Primrec fun q : ℕ × ℕ => raise^[q.1 - 1] p :=
    Primrec.nat_iterate (h := fun (_ : ℕ × ℕ) i => raise i)
      (Primrec.nat_sub.comp .fst (.const 1)) (.const p) (raise_pr.comp .snd).to₂
  exact (query_pr hr (.const 0) .snd).to₂

theorem Reads.changed {x y : Tape} {p : ℕ} (h : Reads y p x) {j : ℕ} (hj : j ≠ 0) (k : ℕ) :
    iter j y (reindex p j k) = iter j x k := by
  cases j with
  | zero => contradiction
  | succ j =>
    rw [iter_succ,iter_succ]
    have hs : Serves (iter j y) (raise^[j] p) 0 (iter j x) := h.iterate j
    exact hs.jump k

theorem red_A {x y : Tape} (h : Red x y) : Red (A x) (A y) := by
  obtain ⟨p,hp⟩ := (red_iff x y).mp h
  have hr0 : Red y (A y) :=
    redBit (((readBit (red_refl (A y))).comp (Primrec₂.natPair.comp (.const 0) .id).computableIn).of_eq
      fun k => A_pair y 0 k)
  have hx := (readBit (red_trans h hr0)).comp (Primrec.snd.comp .unpair).computableIn
  have hg := (readBit (red_refl (A y))).comp
    (Primrec₂.natPair.comp (Primrec.fst.comp .unpair)
      ((reindex_pr p).comp (Primrec.fst.comp .unpair) (Primrec.snd.comp .unpair))).computableIn
  have hb := (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.id (α := ℕ))))
    (.const (0 : ℕ))).decide.computableIn (O := bits (A y))
  have hc := (Primrec.cond (Primrec.fst (β := Bool × Bool) (α := Bool))
    (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).computableIn.comp (hb.pair (hx.pair hg))
  refine redBit (hc.of_eq ?_)
  intro i
  change (bif decide (i.unpair.1 = 0) then x i.unpair.2 else
    A y (Nat.pair i.unpair.1 (reindex p i.unpair.1 i.unpair.2))) = A x i
  rw [A_pair]
  unfold A
  by_cases he : i.unpair.1 = 0
  · simp [he]
  · simp [he,hp.changed he]

end IUA42
