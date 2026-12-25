import Borel
import IUGregoryStrictActualROIndependentProduct

open Set Filter Function EastonGround
open InvariantsUniversality.GregoryFragment InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.GregoryCollapse
open scoped Classical
namespace Pins
noncomputable section
universe u v x
variable {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]

/-- Evaluate a literal regular-open bit name along a descending path. -/
def eval (V : ℕ → ℕ → PosetRO P) (a : Path P) : ValueList :=
  fun i j => decide (a.Hit (roSet (V i j)))

theorem name_eval (V : ℕ → ℕ → PosetRO P) : Name (eval V) := by
  apply name_of_measurable
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => measurable_to_bool ?_
  refine ⟨roSet (V i j),(V i j : LowerSet P).lower,Eventually.of_forall fun a => ?_⟩
  exact decide_eq_true_iff

def pathRead (a : Path P) : BooleanRead (PosetRO P) where
  yes := {b | a.Hit (roSet b)}
  one := ⟨0,roSet_top _⟩
  zero := by rintro ⟨n,h⟩; exact roSet_bot _ h
  up := by
    rintro b c ⟨n,h⟩ le
    exact ⟨n,(condition_le_iff _ _).mp (((condition_le_iff _ _).mpr h).trans le)⟩
  meet := by
    rintro b c ⟨n,h⟩ ⟨m,k⟩
    exact ⟨max n m,(roSet_inf _ _ _).mpr
      ⟨(b : LowerSet P).lower (a.down (le_max_left _ _)) h,
       (c : LowerSet P).lower (a.down (le_max_right _ _)) k⟩⟩

theorem gen_cover (s : Set (PosetRO P)) (hs : sSup s = ⊤) :
    ∀ᶠ a in gen P, (pathRead a).hits s := by
  let d := {p : P | ∃ b ∈ s, p ∈ roSet b}
  have hd : DenseD d := by
    constructor
    · rintro p q h ⟨b,hb,hq⟩
      exact ⟨b,hb,(b : LowerSet P).lower h hq⟩
    · intro p
      rw [sSup_eq_iSup' s] at hs
      obtain ⟨q,hq,b,hb⟩ := condition_choose (D := fun b : s => b.val)
        (show condition p ≤ ⨆ b : s, b.val by rw [hs]; exact le_top)
      exact ⟨q,hq,b.val,b.property,(condition_le_iff _ _).mp hb⟩
  filter_upwards [gen_hit hd] with a ha
  obtain ⟨i,b,hb,hi⟩ := ha
  exact ⟨b,hb,i,hi⟩

theorem gen_value (V : ℕ → ℕ → PosetRO P) (c : EnumerationTest) :
    ∀ᶠ a in gen P, a.Hit (roSet (enumerationBooleanValue V c)) ↔ c.eval (eval V a) := by
  let D := enumerationBooleanCovers V c
  let _ : Countable D := (enumerationBooleanCovers_countable V c).to_subtype
  have hit : ∀ᶠ a in gen P, ∀ s : D, (pathRead a).hits s.val :=
    eventually_countable_forall.mpr fun s => gen_cover s.val (enumerationBooleanCovers_top V c s.property)
  filter_upwards [hit] with a ha
  exact enumerationBoolean_read V c (pathRead a) (fun s hs => ha ⟨s,hs⟩)

theorem forces_iff (V : ℕ → ℕ → PosetRO P) {s : Set ValueList} (hs : MeasurableSet s) :
    ForcesBorel V s ↔ ∀ᶠ a in gen P, eval V a ∈ s := by
  constructor
  · rintro ⟨c,rfl,h⟩
    filter_upwards [gen_value V c] with a ha
    exact ha.mp (h.symm ▸ (show a.Hit (roSet (⊤ : PosetRO P)) from ⟨0,roSet_top _⟩))
  · intro hf
    obtain ⟨c,e⟩ := EnumerationTest.exists_code_of_borel hs
    refine ⟨c,e,eq_top_of_all_roSet _ fun p => (regularize_roSet _ _).mp ?_⟩
    intro q hq
    obtain ⟨a,⟨n,hn⟩,hv,ha⟩ := gen_exists q ((gen_value V c).and hf)
    rw [e] at ha
    obtain ⟨m,hm⟩ := hv.mpr ha
    exact ⟨a.val (max n m),(a.down (le_max_left n m)).trans hn,
      ((enumerationBooleanValue V c : PosetRO P) : LowerSet P).lower (a.down (le_max_right n m)) hm⟩

theorem hit_regular {s : Set P} (ls : IsLowerSet s) :
    ∀ᶠ a in gen P, a.Hit s ↔ a.Hit (roSet (regularOpenOfLower s ls)) := by
  let t : Set P := {p | ∀ q ≤ p, q ∉ s}
  have lt : IsLowerSet t := fun _ _ h ht q hq => ht q (hq.trans h)
  have hd : DenseD (s ∪ t) := by
    refine ⟨ls.union lt,fun p => ?_⟩
    by_cases h : ∃ q ≤ p, q ∈ s
    · obtain ⟨q,hq,h⟩ := h
      exact ⟨q,hq,Or.inl h⟩
    · exact ⟨p,le_rfl,Or.inr fun q hq ha => h ⟨q,hq,ha⟩⟩
  filter_upwards [gen_hit hd] with a ha
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,(mem_regularOpenOfLower _ _ _).mpr fun q hq => ⟨q,le_rfl,ls hq hn⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨n,hn | hn⟩ := ha
    · exact ⟨n,hn⟩
    obtain ⟨q,hq,h⟩ := (mem_regularOpenOfLower _ _ _).mp hi _ (a.down (le_max_left i n))
    exact (hn q (hq.trans (a.down (le_max_right i n))) h).elim

theorem Nice.ro {f : Path P → Prop} (h : Nice f) :
    ∃ b : PosetRO P, ∀ᶠ a in gen P, f a ↔ a.Hit (roSet b) := by
  obtain ⟨s,ls,hs⟩ := h
  exact ⟨regularOpenOfLower s ls,(hs.and (hit_regular ls)).mono fun _ h => h.1.trans h.2⟩

variable {X : Type x} [MeasurableSpace X]

theorem Name.realize {t : Path P → X} (ht : Name t) (C : HostBorelCoding X) :
    ∃ V : ℕ → ℕ → PosetRO P, eval V =ᶠ[gen P] fun a => C.code (t a) := by
  have hb (i j : ℕ) : Nice (fun a => C.code (t a) i j = true) := by
    have m := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp C.embedding.measurable)
    exact ht _ (m (measurableSet_singleton true))
  choose V hV using fun i j => (hb i j).ro
  refine ⟨V,?_⟩
  have h : ∀ᶠ a in gen P, ∀ i j, C.code (t a) i j = true ↔ a.Hit (roSet (V i j)) :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr (hV i)
  filter_upwards [h] with a ha
  funext i j
  change decide (a.Hit (roSet (V i j))) = C.code (t a) i j
  simp only [← ha i j]
  cases C.code (t a) i j <;> decide

theorem Name.coding {t : Path P → X} (ht : Name t) (C : HostBorelCoding X) :
    ∃ V : ℕ → ℕ → PosetRO P, ForcesBorel V (C.code '' univ) ∧
      t =ᶠ[gen P] fun a => C.back (eval V a) := by
  obtain ⟨V,hV⟩ := ht.realize C
  refine ⟨V,(forces_iff V (C.code_image_borel MeasurableSet.univ)).mpr ?_,?_⟩
  · filter_upwards [hV] with a ha
    exact ⟨t a,mem_univ _,ha.symm⟩
  · filter_upwards [hV] with a ha
    rw [ha,C.back_code]

theorem eval_even (V : ℕ → ℕ → PosetRO P) (W : ℕ → ℕ → PosetRO Q)
    (a : Path (P × Q)) :
    evenRead (eval (pairedName (actualPosetROIndependentProduct P Q) V W) a) = eval V a.fst := by
  funext i j
  unfold evenRead eval
  simp only [comp_apply,pairedName_even]
  rfl

theorem eval_odd (V : ℕ → ℕ → PosetRO P) (W : ℕ → ℕ → PosetRO Q)
    (a : Path (P × Q)) :
    oddRead (eval (pairedName (actualPosetROIndependentProduct P Q) V W) a) = eval W a.snd := by
  funext i j
  unfold oddRead eval
  simp only [comp_apply,pairedName_odd]
  rfl

theorem forces_pair_iff (V : ℕ → ℕ → PosetRO P) (W : ℕ → ℕ → PosetRO Q)
    (C : HostBorelCoding X) {E : X → X → Prop}
    (hE : MeasurableSet {p : X × X | E p.1 p.2}) :
    ForcesBorel (pairedName (actualPosetROIndependentProduct P Q) V W)
      {z | E (C.back (evenRead z)) (C.back (oddRead z))} ↔
      ∀ᶠ a in gen (P × Q), E (C.back (eval V a.fst)) (C.back (eval W a.snd)) := by
  rw [forces_iff _ (s := {z | E (C.back (evenRead z)) (C.back (oddRead z))}) (hE.preimage
    ((C.backBorel.comp measurable_evenRead).prodMk (C.backBorel.comp measurable_oddRead)))]
  simp only [mem_ofPred_eq,eval_even,eval_odd]

end
end Pins
#print axioms Pins.name_eval
#print axioms Pins.forces_iff
#print axioms Pins.Name.coding
#print axioms Pins.forces_pair_iff
