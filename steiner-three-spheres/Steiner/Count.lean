module
public import Steiner.Assignment

@[expose] public section

open scoped RealInnerProductSpace
open Set
noncomputable section
namespace Steiner

open scoped Classical

namespace Frame
variable (T : Frame)

lemma test_strict (i : I) : T.strictBall (T.testBall i) := T.strict_corner i (test_open (T.A_gt _))

lemma test_inc (i : I) : T.inclusiveBall (T.testBall i) :=
  (T.inc_iff _).mpr (Or.inl (T.test_strict _))

lemma test_injective : Function.Injective T.testBall := fun _ _ he =>
  (T.corner_unique (test_open (T.A_gt _)) (test_open (T.A_gt _)) he).1

lemma test_contact (i : I) : insphere.contacts (T.testBall i) :=
  (T.insphere_test (test_open (T.A_gt i))).mpr rfl

lemma test_from_insphere {b : Ball} (hb : T.inclusiveBall b) (h : insphere.contacts b) :
    ∃ i, b = T.testBall i := by
  rcases (T.inc_iff b).mp hb with hs | hs
  · obtain ⟨i,x,hx,rfl⟩ := T.strict_rep hs
    have he := (T.insphere_test hx).mp h
    exact ⟨i,by rw [he]; rfl⟩
  subst b
  exact (contacts_ne (by simp [insphere]) h rfl).elim

def with_in (e : T.Touch) : T.Inclusive :=
  ⟨{insphere,T.testBall e.1.1,T.testBall e.1.2},
    trio_intro T.inclusive_pos ⟨(T.inc_iff _).mpr (Or.inr rfl),T.test_inc _,T.test_inc _,
      T.test_contact _,T.test_contact _,(T.testBall_contact _ _).mpr e.2.2⟩⟩

def without_in (p : T.Key) : T.Inclusive :=
  ⟨(T.assign p).1, (T.assign p).2.1,
    fun b hb => (T.inc_iff _).mpr (Or.inl ((T.assign p).2.2.1 b hb)),(T.assign p).2.2.2⟩

def full : T.Key ⊕ T.Touch → T.Inclusive := Sum.elim T.without_in T.with_in

lemma without_in_excl (p : T.Key) : insphere ∉ (T.without_in p).1 :=
  fun h => T.exclusive ((T.assign p).2.2.1 _ h) rfl

lemma with_in_incl (e : T.Touch) : insphere ∈ (T.with_in e).1 := by simp [with_in]

lemma with_ne_without (p : T.Key) (e : T.Touch) : T.without_in p ≠ T.with_in e := by
  intro h
  have hx := T.without_in_excl p
  rw [h] at hx
  exact hx (T.with_in_incl e)

lemma with_in_injective : Function.Injective T.with_in := by
  rintro ⟨⟨i,j⟩,h⟩ ⟨⟨k,l⟩,h'⟩ e
  have ij : i < j := h.1
  have kl : k < l := h'.1
  have eq : ({insphere,T.testBall i,T.testBall j} : Finset Ball) =
      {insphere,T.testBall k,T.testBall l} := congrArg Subtype.val e
  have hi : T.testBall i ∈ ({insphere,T.testBall k,T.testBall l} : Finset Ball) := by rw [← eq]; simp
  have hj : T.testBall j ∈ ({insphere,T.testBall k,T.testBall l} : Finset Ball) := by rw [← eq]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton,T.exclusive (T.test_strict _),
    T.test_injective.eq_iff, false_or] at hi hj
  apply Subtype.ext
  simp only [Prod.mk.injEq]
  rcases hi with hi|hi <;> rcases hj with hj|hj <;>
    simp only [Fin.ext_iff, Fin.lt_def] at * <;>
    constructor <;> omega

lemma full_injective : Function.Injective T.full := by
  rintro (p|e) (q|f) h
  · exact congrArg Sum.inl (T.assign_injective (Subtype.ext (congrArg (fun b : T.Inclusive => b.1) h)))
  · exact (T.with_ne_without p f h).elim
  · exact (T.with_ne_without q e h.symm).elim
  exact congrArg Sum.inr (T.with_in_injective h)

lemma absorb {b c : Ball} (h : Eligible T.inclusiveBall insphere b c) :
    ∃ e : T.Touch, (T.with_in e).1 = {insphere,b,c} := by
  obtain ⟨i,rfl⟩ := T.test_from_insphere h.2.1 h.2.2.2.1
  obtain ⟨j,rfl⟩ := T.test_from_insphere h.2.2.1 h.2.2.2.2.1
  have ht := (T.testBall_contact i j).mp h.2.2.2.2.2
  rcases lt_trichotomy i j with g|g|g
  · exact ⟨⟨(i,j),g,ht⟩,rfl⟩
  · subst j
    exact (contacts_ne (T.inclusive_pos _ h.2.1) h.2.2.2.2.2 rfl).elim
  refine ⟨⟨(j,i),g,(T.δ_sym j i).trans ht⟩,?_⟩
  exact congrArg (fun s => insert insphere s) (Finset.pair_comm (T.testBall j) (T.testBall i))

theorem full_surjective : Function.Surjective T.full := by
  rintro ⟨S,hS⟩
  by_cases h : insphere ∈ S
  · obtain ⟨a,b,c,he,rfl⟩ := trio_elim hS
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h | h | h
    · subst a
      obtain ⟨e,ee⟩ := T.absorb he
      exact ⟨Sum.inr e,Subtype.ext ee⟩
    · subst b
      obtain ⟨e,ee⟩ := T.absorb he.swap12
      exact ⟨Sum.inr e,Subtype.ext (ee.trans (Finset.insert_comm _ _ _))⟩
    · subst c
      obtain ⟨e,ee⟩ := T.absorb he.swap23.swap12
      refine ⟨Sum.inr e,Subtype.ext ?_⟩
      change (T.with_in e).1 = {a,b,insphere}
      rw [ee, Finset.insert_comm, Finset.pair_comm insphere b]
  have ht : Trio T.strictBall S := by
    refine ⟨hS.1,fun b hb => ?_,hS.2.2⟩
    exact ((T.inc_iff b).mp (hS.2.1 b hb)).resolve_right (by rintro rfl; exact h hb)
  obtain ⟨p,hp⟩ := T.assign_surjective ⟨S,ht⟩
  exact ⟨Sum.inl p,Subtype.ext (congrArg (fun b : T.Strict => b.1) hp)⟩

def inclusive_equiv : T.Key ⊕ T.Touch ≃ T.Inclusive :=
  Equiv.ofBijective T.full ⟨T.full_injective,T.full_surjective⟩

theorem inclusive_count : Nat.card T.Inclusive + T.h = 4 := by
  rw [← Nat.card_congr T.inclusive_equiv,Nat.card_sum]
  change Nat.card T.Key + T.h + T.h = 4
  have := T.key_count
  omega

/-- Unordered triples are counted in the fixed tetrahedron, not modulo
isometries. A corner may be used twice, but the two balls are distinct. -/
theorem steiner_count :
    Finite T.Strict ∧ Finite T.Inclusive ∧ T.h ≤ 2 ∧
    Nat.card T.Strict = 4 - 2*T.h ∧ Nat.card T.Inclusive = 4 - T.h ∧
    Nonempty T.Inclusive ∧ (Nonempty T.Strict ↔ T.h < 2) := by
  have hf : Finite T.Strict := Finite.of_injective _ T.strict_equiv.symm.injective
  have hi : Finite T.Inclusive := Finite.of_injective _ T.inclusive_equiv.symm.injective
  have hs := T.strict_count
  have hg := T.inclusive_count
  refine ⟨hf,hi,by omega,by omega,by omega,(Nat.card_pos_iff.mp (by omega)).1,?_⟩
  constructor
  · intro he
    have := Nat.card_pos_iff.mpr ⟨he,hf⟩
    omega
  intro he
  exact (Nat.card_pos_iff.mp (by omega)).1

end Frame
end Steiner
