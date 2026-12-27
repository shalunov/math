import CountJoin

namespace InvariantsUniversality.CountArity.Dock
open Set Function
open scoped Classical
noncomputable section

variable {B Y N I : Type} [MeasurableSpace B] [LinearOrder I]

structure Chart (H : HC Y N I) (q : B → Y) where
  v : B → ℕ → N
  cover : ∀ b, range (v b) = tree H.child (H.root (q b))
  arc : B → ℕ → ℕ → Prop
  link : ∀ n k, MeasurableSet {b | arc b n k}
  children : ∀ b n a, a ∈ H.child (v b n) ↔ ∃ k, arc b n k ∧ v b k = a

namespace Chart
variable {H : HC Y N I} {q : B → Y} (t : Chart H q)

variable [Countable I] (wf : WellFounded ((· < ·) : I → I → Prop))

def down (i : I) (n m : ℕ) (b c : B) :=
  ∀ k, t.arc b n k → ∃ l, t.arc c m l ∧
    ∃ j : Iio i, H.rank (t.v b k) ≤ j.val ∧ t.v b k = t.v c l

omit [Countable I] in
theorem down_iff (i : I) (n m : ℕ) (b c : B) :
    t.down i n m b c ↔ H.rank (t.v b n) ≤ i ∧ H.child (t.v b n) ⊆ H.child (t.v c m) := by
  rw [H.ranks]
  constructor
  · intro h
    constructor
    · intro a ha
      obtain ⟨k,hk,rfl⟩ := (t.children _ _ _).mp ha
      obtain ⟨_,_,j,le,_⟩ := h k hk
      exact le.trans_lt j.property
    · intro a ha
      obtain ⟨k,hk,rfl⟩ := (t.children _ _ _).mp ha
      obtain ⟨l,hl,_,_,e⟩ := h k hk
      exact (t.children _ _ _).mpr ⟨l,hl,e.symm⟩
  · rintro ⟨r,s⟩ k hk
    have ha := (t.children b n _).mpr ⟨k,hk,rfl⟩
    obtain ⟨l,hl,e⟩ := (t.children _ _ _).mp (s ha)
    exact ⟨l,hl,⟨_,r _ ha⟩,le_rfl,e.symm⟩

include wf in
theorem matchLE (i : I) (n m : ℕ) :
    MeasurableSet {p : B × B | H.rank (t.v p.1 n) ≤ i ∧ t.v p.1 n = t.v p.2 m} := by
  induction i using wf.induction generalizing n m with
  | h i ih =>
    have d (u v : ℕ) : MeasurableSet {p : B × B | t.down i u v p.1 p.2} := by
      unfold down
      rw [ofPred_forall]
      refine MeasurableSet.iInter fun k => ((t.link u k).preimage measurable_fst).imp ?_
      rw [ofPred_exists]
      refine MeasurableSet.iUnion fun l => ((t.link v l).preimage measurable_snd).inter ?_
      change MeasurableSet {p : B × B | ∃ j : Iio i, H.rank (t.v p.1 k) ≤ j.val ∧ t.v p.1 k = t.v p.2 l}
      rw [ofPred_exists]
      exact MeasurableSet.iUnion fun j => ih j.val j.property k l
    apply ((d n m).inter ((d m n).preimage measurable_swap)).congr
    ext ⟨b,c⟩
    change t.down i n m b c ∧ t.down i m n c b ↔ _
    rw [t.down_iff,t.down_iff]
    exact ⟨fun h => ⟨h.1.1,H.ext (Subset.antisymm h.1.2 h.2.2)⟩,
      fun ⟨r,e⟩ => by rw [e] at r ⊢; exact ⟨⟨r,Subset.rfl⟩,r,Subset.rfl⟩⟩

include wf

theorem rankAt (i : I) (n : ℕ) : MeasurableSet {b | H.rank (t.v b n) = i} := by
  have le (j : I) : MeasurableSet {b | H.rank (t.v b n) ≤ j} := by
    apply ((t.matchLE wf j n n).preimage (measurable_id.prodMk measurable_id)).congr
    ext b
    exact and_iff_left rfl
  have lt : MeasurableSet {b | ∃ j : Iio i, H.rank (t.v b n) ≤ j.val} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun j => le j.val
  apply ((le i).diff lt).congr
  ext b
  exact ⟨fun ⟨h,k⟩ => h.eq_or_lt.resolve_right fun l => k ⟨⟨_,l⟩,le_rfl⟩,
    fun h => ⟨h.le,fun ⟨j,e⟩ => (not_lt.mpr h.ge) (e.trans_lt j.property)⟩⟩

theorem equal (n m : ℕ) : MeasurableSet {p : B × B | t.v p.1 n = t.v p.2 m} := by
  apply (MeasurableSet.iUnion fun i => t.matchLE wf i n m).congr
  ext p
  exact ⟨fun h => (mem_iUnion.mp h).elim fun _ k => k.2,
    fun h => mem_iUnion.mpr ⟨_,le_rfl,h⟩⟩

include t in
theorem tests : H.subTests q := by
  intro i
  have test : MeasurableSet {p : B × B | ∀ n, H.rank (t.v p.1 n) = i →
      ∃ m, t.v p.1 n = t.v p.2 m} := by
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun n => ((t.rankAt wf i n).preimage measurable_fst).imp ?_
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun m => t.equal wf n m
  apply test.congr
  ext ⟨b,c⟩
  constructor
  · rintro h z ⟨hz,hi⟩
    rw [← t.cover] at hz
    obtain ⟨n,rfl⟩ := hz
    obtain ⟨m,e⟩ := h n hi
    exact ⟨(t.cover c) ▸ (show t.v b n ∈ range (t.v c) from ⟨m,e.symm⟩),hi⟩
  · intro h n hn
    have k := (h (show t.v b n ∈ H.L i (q b) from ⟨(t.cover b) ▸ mem_range_self n,hn⟩)).1
    change t.v b n ∈ tree H.child (H.root (q c)) at k
    rw [← t.cover] at k
    obtain ⟨m,e⟩ := k
    exact ⟨m,e.symm⟩

theorem atNode (a : N) (k : ℕ) : MeasurableSet {b | t.v b k = a} := by
  by_cases h : ∃ c l, t.v c l = a
  · obtain ⟨c,l,rfl⟩ := h
    exact (t.equal wf k l).preimage (measurable_id.prodMk (measurable_const (a := c)))
  · apply MeasurableSet.empty.congr
    ext b
    exact iff_of_false (notMem_empty _) (fun e => h ⟨b,k,e⟩)

theorem member (a : N) (n : ℕ) : MeasurableSet {b | a ∈ H.child (t.v b n)} := by
  apply (MeasurableSet.iUnion fun k => (t.link n k).inter (t.atNode wf a k)).congr
  ext b
  exact mem_iUnion.trans (t.children b n a).symm

theorem coded {A : Set N} (num : A ↪ ℕ) (n : ℕ) :
    Measurable (fun b => H.code num (t.v b n)) := by
  let : Countable A := num.injective.countable
  apply Measurable.of_eval
  intro k
  have h : MeasurableSet {b | ∃ a : A, num a = k ∧ a.val ∈ H.child (t.v b n)} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun a =>
      (MeasurableSet.const (num a = k)).inter (t.member wf a.val n)
  apply measurable_to_countable'
  intro u
  change MeasurableSet {b | H.code num (t.v b n) k = u}
  cases u
  · simp only [HC.code,decide_eq_false_iff_not]
    exact h.compl
  · simp only [HC.code,decide_eq_true_iff]
    exact h

include t in
theorem reader : H.Reader q := by
  intro i A num
  let g (b : B) (n : ℕ) :=
    if H.rank (t.v b n) = i then some (H.code num (t.v b n)) else none
  refine ⟨g,?_,fun b _ => ?_⟩
  · have cs : Continuous (some : Cantor → Option Cantor) :=
      tag_closed_embedding.isInducing.continuous_iff.mpr
        (continuous_const.prodMk continuous_id)
    exact Measurable.of_eval fun n =>
      Measurable.ite (t.rankAt wf i n) (cs.measurable.comp (t.coded wf num n)) measurable_const
  · ext w
    constructor
    · rintro ⟨n,hn⟩
      unfold g at hn
      split at hn
      · next hr => exact ⟨_,⟨(t.cover b) ▸ mem_range_self n,hr⟩,Option.some.inj hn⟩
      · contradiction
    · rintro ⟨z,⟨hz,hi⟩,rfl⟩
      rw [← t.cover] at hz
      obtain ⟨n,rfl⟩ := hz
      exact ⟨n,ite_eq_left hi⟩

include t in
theorem pulled {c : X → Y} (hc : Copy q c) (i : I) :
    MeasurableSet {p : Names × Names | H.L i (c (x p.1)) = H.L i (c (x p.2))} := by
  obtain ⟨g,mg,hg⟩ := hc.2
  apply ((H.eqTest (t.tests wf) i).preimage (mg.prodMap mg)).congr
  ext p
  simp only [mem_preimage,mem_ofPred_eq,Prod.map_fst,Prod.map_snd,hg]

end Chart
end
end InvariantsUniversality.CountArity.Dock
