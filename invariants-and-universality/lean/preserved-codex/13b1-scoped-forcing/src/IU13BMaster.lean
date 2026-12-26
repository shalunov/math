import IU13BStock

/-! The countable-candidate construction up through the assignment part.
No existence of a transitive ground is inferred from syntactic consistency. -/
noncomputable section
namespace IU13B.Internal
open IUActualGroundForcing IU13B.First.Ground ZFSet
open scoped Classical

variable {M : Z} {P : InternalForcing M}

/-- Enumerate the sets in the given countable ground. Meet each dense one,
starting below a specified condition, and take the upward closure. -/
theorem generic_through [Countable ↥M] (p : P.Conditions) :
    ∃ G : Set P.Conditions, Generic P G ∧ p ∈ G := by
  let : Nonempty ↥M := ⟨⟨P.carrier,P.carrier_mem⟩⟩
  obtain ⟨d,hd⟩ := exists_surjective_nat ↥M
  let dense (D : Z) := ∀ a : P.Conditions, ∃ b : P.Conditions, P.le b a ∧ b.val ∈ D
  have step (n : ℕ) (a : P.Conditions) :
      ∃ b, P.le b a ∧ (dense (d n).val → b.val ∈ (d n).val) := by
    by_cases h : dense (d n).val
    · obtain ⟨b,hb,k⟩ := h a
      exact ⟨b,hb,fun _ => k⟩
    · exact ⟨a,P.refl a,fun hu => (h hu).elim⟩
  choose next hn using step
  let f (n : ℕ) : P.Conditions := Nat.rec p (fun k a => next k a) n
  have mono {i j : ℕ} (h : i ≤ j) : P.le (f j) (f i) := by
    induction j, h using Nat.le_induction with
    | base => exact P.refl _
    | succ n _ ih => exact P.trans (p := f (n+1)) (q := f n) (r := f i) (hn n (f n)).1 ih
  let G := {q | ∃ n, P.le (f n) q}
  have contains (n : ℕ) : f n ∈ G := ⟨n,P.refl _⟩
  refine ⟨G,⟨⟨_,contains 0⟩,?_,?_,?_⟩,contains 0⟩
  · rintro a b ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨_,contains (max i j),P.trans (q := f i) (mono (le_max_left i j)) hi,
      P.trans (q := f j) (mono (le_max_right i j)) hj⟩
  · rintro a b ⟨n,h⟩ k
    exact ⟨n,P.trans (q := a) h k⟩
  · intro D hD _ h
    obtain ⟨n,he⟩ := hd ⟨D,hD⟩
    have k : (d n).val = D := congrArg Subtype.val he
    rw [← k] at h ⊢
    exact ⟨_,contains (n+1),(hn n (f n)).2 h⟩

variable (A : Assigned P) (B : ModelsGround M) (U : SequenceFragment M) (V : ModelsRead M)

include A B U V in
theorem assignment_union [Countable ↥M] {G : Set P.Conditions} (hg : Generic P G) :
    ∃ a : Assignment, graph a = sUnion (filterSet P G) ∧
      (∀ x : C, a.val x ≠ none ↔ tape x ∈ M) ∧
      (∀ p ∈ G, p.val ⊆ graph a) := by
  obtain ⟨F,hF,_,_,e⟩ := first_generic P A B U V hg
  let v (x : C) := if tape x ∈ M then some (F x) else none
  have dom (x : C) : v x ≠ none ↔ tape x ∈ M := by simp [v]
  have small : {x | v x ≠ none}.Countable := by
    let f (x : {x | v x ≠ none}) : ↥M := ⟨tape x.val, (dom x.val).mp x.property⟩
    have inj : Function.Injective f := fun _ _ h =>
      Subtype.ext (tape_inj (congrArg Subtype.val h))
    exact inj.countable
  have fixed (x : C) (hx : E x) : v x = some (fun _ => false) := by
    obtain ⟨p,_⟩ := hg.nonempty
    obtain ⟨a,ha⟩ := ((A.carrier _).mp p.property).2.2
    have h := (old_iff P A B U V p x).mpr
      ⟨a,ha.symm ▸ p.property,by rw [a.fixed x hx]; simp⟩
    simp [v,h,hF x hx]
  let a : Assignment := ⟨v,small,fixed⟩
  have eq : graph a = sUnion (filterSet P G) := by
    rw [e]
    apply ZFSet.ext
    intro z
    constructor
    · intro h
      obtain ⟨xy,rfl⟩ := mem_range.mp h
      have hxy : v xy.val.1 = some xy.val.2 := xy.property
      have hm := (dom xy.val.1).mp (by rw [hxy]; simp)
      have hy : F xy.val.1 = xy.val.2 := by simpa [v,hm] using hxy
      exact mem_range.mpr ⟨⟨xy.val.1,hm⟩,congrArg (fun y => pair (tape xy.val.1) (tape y)) hy⟩
    · intro h
      obtain ⟨x,rfl⟩ := mem_range.mp h
      exact mem_graph.mpr (show v x.val = some (F x.val) by simp [v,x.property])
  exact ⟨a,eq,dom,fun p hp _ h => eq.symm ▸ mem_sUnion.mpr
    ⟨p.val,(mem_filterSet P G p).mpr hp,h⟩⟩

include A B U V in
theorem reflect_compatibility (q r : P.Conditions) (b : Assignment)
    (hq : q.val ⊆ graph b) (hr : r.val ⊆ graph b) :
    ∃ t : P.Conditions, P.le t q ∧ P.le t r := by
  obtain ⟨u,hu⟩ := ((A.carrier _).mp q.property).2.2
  obtain ⟨v,hv⟩ := ((A.carrier _).mp r.property).2.2
  rw [← hu] at hq
  rw [← hv] at hr
  have agree (x y z : C) (h : u.val x = some y) (k : v.val x = some z) : y = z :=
    Option.some.inj (((graph_ext.mp hq) x y h).symm.trans ((graph_ext.mp hr) x z k))
  have ht := (stock A B U V).merge u (show graph u ∈ P.carrier from hu.symm ▸ q.property) v (show graph v ∈ P.carrier from hv.symm ▸ r.property) agree
  refine ⟨⟨graph (u.join v),ht⟩,(A.order _ _).mpr ?_,(A.order _ _).mpr ?_⟩
  · rw [← hu]
    exact graph_ext.mpr (u.join_left v)
  · rw [← hv]
    exact graph_ext.mpr (Assignment.join_right agree)

/- A single countable assignment chooses the first generic over a given
countable candidate. No stronger assignment can admit a rejected condition. -/
include A B U V in
theorem first_master [Countable ↥M] (H : ModelsCuts M) (p : P.Conditions) :
    ∃ (G : Set P.Conditions) (a : Assignment), Generic P G ∧ p ∈ G ∧
      graph a = sUnion (filterSet P G) ∧ (∀ x, a.val x ≠ none ↔ tape x ∈ M) ∧
      ∀ b : Assignment, b.Ext a → ∀ q : P.Conditions, (q ∈ G ↔ q.val ⊆ graph b) := by
  obtain ⟨G,hg,hp⟩ := generic_through p
  obtain ⟨a,ha,dom,sub⟩ := assignment_union A B U V hg
  refine ⟨G,a,hg,hp,ha,dom,fun b hb q => ⟨fun h _ k => graph_ext.mpr hb (sub q h k), ?_⟩⟩
  intro hq
  obtain ⟨D,hD,spec⟩ := (cuts P B H).split _ P.carrier_mem _ P.order_mem _
    (P.down P.carrier_mem q.property)
  have sd : D ⊆ P.carrier := fun {z} h => ((spec _ (P.down hD h)).mp h).1
  have dense (r : P.Conditions) : ∃ t : P.Conditions, P.le t r ∧ t.val ∈ D := by
    by_cases h : ∃ t ∈ P.carrier, pair t r.val ∈ P.orderCode ∧ pair t q.val ∈ P.orderCode
    · obtain ⟨t,ht,htr,htq⟩ := h
      exact ⟨⟨_,ht⟩,htr,(spec _ (P.down P.carrier_mem ht)).mpr ⟨ht,Or.inl htq⟩⟩
    · exact ⟨r,P.refl _,(spec _ (P.down P.carrier_mem r.property)).mpr
        ⟨r.property,Or.inr h⟩⟩
  obtain ⟨r,hr,k⟩ := hg.meets hD sd dense
  rcases ((spec _ (P.down hD k)).mp k).2 with h | h
  · exact hg.upward hr h
  · obtain ⟨t,htq,htr⟩ := reflect_compatibility A B U V q r b hq
      (fun _ z => graph_ext.mpr hb (sub _ hr z))
    exact (h ⟨t.val,t.property,htr,htq⟩).elim

end IU13B.Internal
