import ChainLift
import Borel
import Mathlib.SetTheory.Cardinal.Arithmetic

open Set Filter Function
open scoped Classical

namespace Pins
noncomputable section
universe x y u v
namespace ChainLift

variable {I : Type u} {J : Type v} {Y : Type y} [MeasurableSpace Y]

theorem Reads.name {r : I → Y} {t : Path (Big I) → Y} (h : Reads r t) : Name t := by
  intro s hs
  refine ⟨{p : Big I | ∀ i ∈ p.val, r i ∈ s},fun p q hl hq i hi =>
    hq i ((show q.val ⊆ p.val from hl) hi),?_⟩
  filter_upwards [h s hs] with a ha
  obtain ⟨m,hm⟩ := ha
  constructor
  · exact fun ht => ⟨m,fun i hi => (hm i hi).mp ht⟩
  · rintro ⟨n,hn⟩
    obtain ⟨i,hi,hi'⟩ := meet a m n
    exact (hm i hi).mpr (hn i hi')

def push (e : J ↪ I) (s : Big J) : Big I :=
  ⟨e '' s.val,fun h => s.property ((h.preimage e.injective).mono
    (fun _ hi => mem_image_of_mem e hi))⟩

theorem push_mono (e : J ↪ I) : Monotone (push e) :=
  fun _ _ h => image_mono h

theorem push_lift (e : J ↪ I) (p : Big J) (q : Big I) (h : q ≤ push e p) :
    ∃ p' ≤ p, push e p' = q := by
  let u := e ⁻¹' q.val
  have eq : e '' u = q.val := by
    refine image_preimage_eq_of_subset ?_
    exact (show q.val ⊆ e '' p.val from h).trans (image_subset_range _ _)
  have hu : ¬u.Countable := fun c => q.property (eq ▸ c.image e)
  refine ⟨⟨u,hu⟩,?_,Subtype.ext eq⟩
  intro i hi
  obtain ⟨j,hj,hji⟩ := (show q.val ⊆ e '' p.val from h) (show e i ∈ q.val from hi)
  exact e.injective hji ▸ hj

def along (e : J ↪ I) (a : Path (Big J)) : Path (Big I) :=
  ⟨push e ∘ a.val, (push_mono e).comp_antitone a.down⟩

theorem along_gen (e : J ↪ I) : Tendsto (along e) (gen (Big J)) (gen (Big I)) :=
  gen_project (push e) (push_mono e) (push_lift e) _ (fun _ _ => rfl)

theorem along_pair_gen (e : J ↪ I) :
    Tendsto (fun a : Path (Big J × Big I) => (along e a.fst).pair a.snd)
      (gen (Big J × Big I)) (gen (Big I × Big I)) := by
  refine @gen_project (Big J × Big I) (Big I × Big I) inferInstance inferInstance (fun p : Big J × Big I => (push e p.1,p.2))
    (fun _ _ h => ⟨push_mono e h.1,h.2⟩) ?_ _ (fun _ _ => rfl)
  intro p q h
  obtain ⟨p',h',eq⟩ := push_lift e p.1 q.1 h.1
  exact ⟨(p',q.2),⟨h',h.2⟩,Prod.ext eq rfl⟩

theorem Reads.along {r : I → Y} {t : Path (Big I) → Y} (h : Reads r t) (e : J ↪ I) :
    Reads (r ∘ e) (t ∘ ChainLift.along e) := by
  intro s hs
  filter_upwards [(along_gen e).eventually (h s hs)] with a ha
  obtain ⟨n,hn⟩ := ha
  exact ⟨n,fun i hi => hn _ (mem_image_of_mem e hi)⟩

theorem two_embeddings (p : Big I) :
    ∃ e d : p.val ↪ I, (∀ i, e i ∈ p.val) ∧ (∀ i, d i ∈ p.val) ∧ (∀ i, e i ≠ d i) := by
  have : Uncountable p.val := not_countable_iff.mp (fun h => p.property (countable_coe_iff.mp h))
  obtain ⟨k⟩ : Nonempty ((p.val ⊕ p.val) ≃ p.val) := by
    apply Cardinal.eq.mp
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.add_mk_eq_self]
  let e : p.val ↪ I := ⟨fun i => k (Sum.inl i),
    fun _ _ h => Sum.inl.inj (k.injective (Subtype.ext h))⟩
  let d : p.val ↪ I := ⟨fun i => k (Sum.inr i),
    fun _ _ h => Sum.inr.inj (k.injective (Subtype.ext h))⟩
  exact ⟨e,d,fun i => (k (Sum.inl i)).property,fun i => (k (Sum.inr i)).property,
    fun i h => Sum.inl_ne_inr (k.injective (Subtype.ext (show
      (k (Sum.inl i)).val = (k (Sum.inr i)).val from h)))⟩

/-- An independent fixed coordinate cannot match a generic distinguished
entry. A putative matching rectangle would give two matches with the same
right-hand value by using two disjoint copies of its left condition.
The left-hand copies need not be independent of one another. -/
theorem no_match {X : Type x} [MeasurableSpace X] (F : Setoid X)
    (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    {r : I → Y} {t : Path (Big I) → Y} (hr : Reads r t)
    (f g : Y → X) (mf : Measurable f) (mg : Measurable g)
    (sep : ∀ i j, F.r (f (r i)) (f (r j)) → i = j) :
    ∀ᶠ a in gen (Big I × Big I), ¬F.r (f (t a.fst)) (g (t a.snd)) := by
  obtain ⟨s,ls,hs⟩ := ((hr.name.comp mf).prod (hr.name.comp mg)) _ mF
  have empty : ∀ p : Big I × Big I, p ∉ s := by
    intro p hp
    obtain ⟨e,d,he,hd,ne⟩ := two_embeddings p.1
    have dis : ∀ᶠ a in gen (Big p.1.val), ¬ F.r (f (t (along e a))) (f (t (along d a))) := by
      have hm : MeasurableSet {z : Y × Y | F.r (f z.1) (f z.2)} :=
        mF.preimage ((mf.comp measurable_fst).prodMk (mf.comp measurable_snd))
      filter_upwards [((hr.along e).prod (hr.along d)) _ hm] with a ha
      obtain ⟨n,hn⟩ := ha
      obtain ⟨i,hi⟩ := big_nonempty (a.val n)
      exact fun h => ne i (sep _ _ ((hn i hi).mp h))
    let top : Big p.1.val := ⟨univ,fun c => p.1.property (countable_coe_iff.mp (countable_univ_iff.mp c))⟩
    obtain ⟨a,⟨m,hm⟩,h₁,h₂,h₃⟩ := gen_exists (top,p.2)
      (((along_pair_gen e).eventually hs).and
        (((along_pair_gen d).eventually hs).and (gen_fst.eventually dis)))
    have enter (k : p.1.val ↪ I) (hk : ∀ i, k i ∈ p.1.val) :
        ((along k a.fst).pair a.snd).Hit s :=
      ⟨m,ls (show ((along k a.fst).pair a.snd).val m ≤ p from
        ⟨show k '' (a.fst.val m).val ⊆ p.1.val from image_subset_iff.mpr (fun _ _ => hk _),hm.2⟩) hp⟩
    exact h₃ (F.trans (h₁.mpr (enter e he)) (F.symm (h₂.mpr (enter d hd))))
  filter_upwards [hs] with a ha
  exact fun h => let ⟨_,hn⟩ := ha.mp h; empty _ hn

end ChainLift

open ChainLift

/-- Every Borel image of a standard Borel space that is a chain of
countable F-rosters uses only countably many classes. This applies also
when no Borel selector for F exists. -/
theorem chain_countable {X : Type x} {Y : Type y}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (f : Y → ℕ → X) (mf : Measurable f)
    (chain : ∀ a b : Y, (∀ i, ∃ j, F.r (f a i) (f b j)) ∨
      (∀ i, ∃ j, F.r (f b i) (f a j))) :
    ∃ q : Set X, q.Countable ∧ ∀ a : Y, ∀ n, ∃ x ∈ q, F.r (f a n) x := by
  let E (n : ℕ) : Setoid Y :=
    ⟨fun a b => F.r (f a n) (f b n),⟨fun _ => F.refl _,F.symm,F.trans⟩⟩
  have ct (n : ℕ) : Countable (Quotient (E n)) := by
    by_contra hn
    let I := Quotient (E n)
    let r : I → Y := Quotient.out
    let top : Big I := ⟨univ,fun c => hn (countable_univ_iff.mp c)⟩
    have : Nonempty Y := (big_nonempty top).to_subtype.map (fun i => r i.val)
    obtain ⟨t,hr⟩ := exists_reads r
    have bad (j : ℕ) : ∀ᶠ a in gen (Big I × Big I),
        ¬ F.r (f (t a.fst) n) (f (t a.snd) j) := by
      apply no_match F mF hr (fun a => f a n) (fun a => f a j)
        ((measurable_pi_apply n).comp mf) ((measurable_pi_apply j).comp mf)
      exact fun i k h => Quotient.out_equiv_out.mp h
    have both := eventually_countable_forall.mpr bad
    obtain ⟨a,_,l,r'⟩ := gen_exists (top,top) (both.and (gen_swap.eventually both))
    rcases chain (t a.fst) (t a.snd) with h|h
    · obtain ⟨j,hj⟩ := h n
      exact l j hj
    · obtain ⟨j,hj⟩ := h n
      exact r' j hj
  let Q (n : ℕ) := Set.range (fun i : Quotient (E n) => f i.out n)
  refine ⟨⋃ n, Q n,countable_iUnion (fun n => by
    have := ct n
    exact countable_range _),?_⟩
  intro a n
  let i := Quotient.mk (E n) a
  exact ⟨f i.out n,mem_iUnion.mpr ⟨n,mem_range_self i⟩,
    show (E n).r a i.out from Quotient.exact (show Quotient.mk (E n) a = Quotient.mk (E n) i.out from i.out_eq.symm)⟩

end
end Pins

#print axioms Pins.ChainLift.no_match
#print axioms Pins.chain_countable
