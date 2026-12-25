import GH.Normal
import GH.Quant
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

namespace GH
universe u
variable {X : Type u}

structure Borels (G : SimpleGraph X) (K : Exhaust G) [MeasurableSpace X] : Prop where
  adj : MeasurableSet {p : X × X | G.Adj p.1 p.2}
  rel : ∀ i, MeasurableSet {p : X × X | K.rel i p.1 p.2}

variable {G : SimpleGraph X} [MeasurableSpace X] [StandardBorelSpace X] {K : Exhaust G}
  (q : Quant G)
include q

theorem meas_large (n : ℕ) {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
    (v : Y → X) (hv : Measurable v) (s : Y → Set X)
    (hs : MeasurableSet {p : Y × X | p.2 ∈ s p.1}) (hf : ∀ y, (s y).Finite)
    (hr : ∀ y, ∀ w ∈ s y, G.Reachable (v y) w) :
    MeasurableSet {y | n < (s y).ncard} := by
  induction n generalizing Y with
  | zero =>
    refine (q v hv (fun y w => w ∈ s y) hs).congr (Set.ext fun y => ?_)
    exact Iff.trans ⟨fun ⟨w,_,h⟩ => ⟨w,h⟩, fun ⟨w,h⟩ => ⟨w,hr y w h,h⟩⟩
      (Set.ncard_pos (hf y)).symm
  | succ n ih =>
    have h := ih (fun p : Y × X => v p.1) (hv.comp measurable_fst)
      (fun p => s p.1 \ {p.2})
      ((hs.preimage (measurable_fst.fst.prodMk measurable_snd)).inter
        (measurableSet_eq_fun measurable_snd measurable_fst.snd).compl)
      (fun p => (hf p.1).sdiff) (fun p w hw => hr p.1 w hw.1)
    refine (q v hv (fun y w => w ∈ s y ∧ n < (s y \ {w}).ncard) (hs.inter h)).congr
      (Set.ext fun y => ?_)
    change (∃ w, _ ∧ w ∈ s y ∧ _) ↔ n + 1 < (s y).ncard
    constructor
    · rintro ⟨w,_,hw,h'⟩
      rwa [← Set.ncard_sdiff_singleton_add_one hw (hf y), Nat.succ_lt_succ_iff]
    · intro h'
      obtain ⟨w, hw⟩ := (Set.ncard_pos (hf y)).mp (by omega)
      rw [← Set.ncard_sdiff_singleton_add_one hw (hf y), Nat.succ_lt_succ_iff] at h'
      exact ⟨w,hr y w hw,hw,h'⟩

variable (h : Borels G K)
include h

theorem meas_E (m : ℕ) : MeasurableSet {p : X × X | E K m p.1 p.2} := by
  simp only [E, Set.ofPred_or, Set.ofPred_exists]
  refine (measurableSet_eq_fun measurable_fst measurable_snd).union (.iUnion fun i =>
    ((MeasurableSet.const (i ≤ m)).inter ((h.rel i).inter ?_)))
  have b := meas_large q (m+1) id measurable_id (fun v => {z | K.rel i v z})
    (h.rel i) (K.fin i) (fun v z e => (K.reach v z).mpr ⟨i,e⟩)
  exact (b.compl.preimage measurable_fst).congr (Set.ext fun _ => Nat.not_lt)

theorem meas_a [G.LocallyFinite] : Measurable (a G K) := by
  refine Measurable.of_eval fun n => measurable_of_Iic fun m => ?_
  have b := q id measurable_id (fun v w => Near G n v w ∧ ¬ E K m v w)
    ((meas_near q h.adj n).inter (meas_E q h m).compl)
  refine b.compl.congr (Set.ext fun v => ?_)
  change (¬ ∃ w, _ ∧ _ ∧ _) ↔ a G K v n ≤ m
  rw [a_le]
  exact ⟨fun f w e => Classical.byContradiction fun d => f ⟨w, near_reach e, e, d⟩,
    fun f ⟨w,_,e,d⟩ => d (f w e)⟩
end GH
