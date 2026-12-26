import IUYuJoin
import IUYuFixedMass
import IUYuStrategyPlay
import IUYuComparison

open Set MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open Descriptive GaleStewartGame
open InvariantsUniversality.Chapter8.MissingMass (join split split_join join_continuous)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat tapeOracle ActualTuringLe)
open InvariantsUniversality.Chapter8.ConeGame8111 (board Follows x z ban)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode)

namespace InvariantsUniversality.Chapter8.YuRawCone8114

def degreeSaturation (K : Set Tape) : Set Tape :=
  {w | ∃ y ∈ K, actualTapeDegreeSame w y}

theorem saturation_invariant (K : Set Tape) (u v : Tape)
    (h : actualTapeDegreeSame u v) : u ∈ degreeSaturation K ↔ v ∈ degreeSaturation K := by
  have e := actualTapeDegreeSame_equivalence
  exact ⟨fun ⟨y, hy, hu⟩ => ⟨y, hy, e.trans (e.symm h) hu⟩,
    fun ⟨y, hy, hv⟩ => ⟨y, hy, e.trans h hv⟩⟩

theorem closed_saturation_borel {K : Set Tape} (hk : IsClosed K) :
    MeasurableSet (degreeSaturation K) := by
  let P := {p : Tape × Tape | actualTapeDegreeSame p.1 p.2 ∧ p.2 ∈ K}
  have hm : MeasurableSet P :=
    actualTapeDegreeSame_borel.inter (hk.measurableSet.preimage measurable_snd)
  have hc (w : Tape) : {y | (w,y) ∈ P}.Countable :=
    (actualTapeDegreeSame_countable w).mono fun _ hy => hy.1
  obtain ⟨G, hG, hi, _, hu⟩ :=
    LusinNovikov.exists_disjoint_injOn_fst_iUnion_eq_of_countable_sections hm hc
  have he : degreeSaturation K = Prod.fst '' P := by
    ext w
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨(w,y), ⟨h, hy⟩, rfl⟩
    · rintro ⟨⟨u,y⟩, ⟨h, hy⟩, rfl⟩
      exact ⟨y, hy, h⟩
  rw [he, ← hu, Set.image_iUnion]
  exact MeasurableSet.iUnion fun i => (hG i).image_of_measurable_injOn measurable_fst (hi i)

theorem closed_saturation_full {K : Set Tape} (hk : IsClosed K) (hp : 0 < fairHaar K) :
    fairHaar (degreeSaturation K) = 1 := by
  have hsub : K ⊆ degreeSaturation K :=
    fun w hw => ⟨w, hw, actualTapeDegreeSame_equivalence.refl w⟩
  exact (invariant_borel_fair_zero_one _ (closed_saturation_borel hk)
    (saturation_invariant K)).resolve_left (hp.trans_le (measure_mono hsub)).ne'

/-- A collision on a concrete legal play defeats each proposed II strategy. -/
theorem fixed_collision {f : Tape → Tape}
    (hi : ∀ u v, actualTapeDegreeSame u v → actualTapeDegreeSame (f u) (f v))
    (hl : Law f) (S : Strategy (board (3/4) (1/8)) .zero) :
    ∃ t : Tape, physicalTapeReducesTo (strategyCode S) t ∧
    ∃ r : Tree.body (board (3/4) (1/8)), Follows S r ∧ x r.val = t ∧
      ActualTotalRecursiveIn (tapeOracle t) r.val ∧
      rawSuccess (A_f f) (x r.val) (z r.val) (fun n => (ban r.val n).carrier) := by
  obtain ⟨K, hk, hp, hav⟩ := fixed_mass (playZero S) (playZero_ban S)
  obtain ⟨a, ha⟩ := (hl _ (closed_saturation_borel hk) (saturation_invariant K)).mpr
    (closed_saturation_full hk hp)
  obtain ⟨t, hat, hct⟩ := tape_cones_meet a (strategyCode S)
  obtain ⟨y, hy, he⟩ := ha t hat
  obtain ⟨hr, hz⟩ := playZero_code S t hct
  refine ⟨t, hct, playZero S t, playZero_follows S t, playZero_x S t, hr, ?_⟩
  rw [playZero_x, rawSuccess_iff]
  have hd : actualTapeDegreeSame (join (t,z (playZero S t).val)) t :=
    ⟨join_upper (ActualTuringLe.refl t) hz, (join_projects _ _).1⟩
  exact ⟨y, actualTapeDegreeSame_equivalence.trans (hi _ _ hd) he, fun n => hav t n y hy⟩

theorem fixed_I {f : Tape → Tape} (hf : Measurable f)
    (hi : ∀ u v, actualTapeDegreeSame u v → actualTapeDegreeSame (f u) (f v))
    (hl : Law f) :
    ∃ S : Strategy (board (3/4) (1/8)) .one, ∀ r : Tree.body (board (3/4) (1/8)),
      Follows S r → rawSuccess (A_f f) (x r.val) (z r.val)
        (fun n => (ban r.val n).carrier) := by
  apply (A_f_determined hi hf (3/4) (1/8)).resolve_right
  rintro ⟨S, hw⟩
  obtain ⟨_, _, r, hr, _, _, hwin⟩ := fixed_collision hi hl S
  exact hw r hr hwin

/-- A single base codes a winning strategy. Each effective open name may
    depend on the oracle. The same base works for every such name. -/
theorem fixed_cone {f : Tape → Tape} (hf : Measurable f)
    (hi : ∀ u v, actualTapeDegreeSame u v → actualTapeDegreeSame (f u) (f v))
    (hl : Law f) :
    ∃ S : Strategy (board (3/4) (1/8)) .one,
      (∀ r : Tree.body (board (3/4) (1/8)), Follows S r →
        rawSuccess (A_f f) (x r.val) (z r.val) (fun n => (ban r.val n).carrier)) ∧
      ∀ b : Tape, physicalTapeReducesTo (strategyCode S) b →
      ∀ V : Set Tape, EffectiveOpen b V → fairHaar V ≤ ENNReal.ofReal (1/2) →
      ∃ y : Tape, actualTapeDegreeSame (f b) y ∧ y ∉ V := by
  obtain ⟨S, hw⟩ := fixed_I hf hi hl
  refine ⟨S, hw, ?_⟩
  intro b hb V hv hm
  obtain ⟨C, hC, hr, hu⟩ := effective_split b V hv hm
  obtain ⟨r, hfol, hz, hban, _, hx⟩ := playOne_code S b hb C hC hr
  have h := hw r hfol
  rw [hz, hban] at h
  obtain ⟨y, hy, ha⟩ := h
  have hd : actualTapeDegreeSame b (join (x r.val,b)) :=
    ⟨(join_projects _ _).2, join_upper hx (ActualTuringLe.refl b)⟩
  exact ⟨y, actualTapeDegreeSame_equivalence.trans (hi _ _ hd) hy, hu ▸ ha⟩

end InvariantsUniversality.Chapter8.YuRawCone8114
