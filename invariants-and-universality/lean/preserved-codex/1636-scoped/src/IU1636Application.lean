import IU1636Packing
import IU156Sharp
import IU1636Varieties
import IU1636Borel
import KunenBorelShiftForwardExact
import Mathlib.Tactic.NormNum

/-! Ordinary mathematical consequences in a universe where the realized
test and the stated arithmetic hold. These are the original public carriers
of §§15.6 and 16.2. No quotient of a checked sort is identified with the
external power set of that sort. -/
noncomputable section
namespace IU.Model1636

open scoped Cardinal Classical
open IU.Root IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open InvariantsUniversality.KunenBorel

abbrev nu : Cardinal.{0} := ℵ_ 1
abbrev lam : Cardinal.{0} := ℵ_ 2
abbrev theta : Cardinal.{0} := ℵ_ 3
abbrev Labels := Packing.Slot lam
abbrev Square := Fin 2 → Labels
def axis (i : Fin 2) (x : Square) : Labels := x i

theorem label_card : #Labels = lam := Cardinal.mk_ord_toType _

def ClosedUnion (R : Set (Cantor × Cantor)) : Prop :=
  ∃ C : ℕ → Set (Cantor × Cantor), (∀ n, IsClosed (C n)) ∧ R = ⋃ n, C n

theorem measurable_closed_union {R : Set (Cantor × Cantor)} (hr : ClosedUnion R) :
    MeasurableSet R := by
  obtain ⟨C,hC,rfl⟩ := hr
  exact MeasurableSet.iUnion fun n => (hC n).measurableSet

theorem continuous_row (n : ℕ) : Continuous (fun x => cantorRow x n) :=
  continuous_pi fun i => continuous_apply (Nat.pair n i)

/-- Every bit-one set is a continuous preimage of the very same test. -/
theorem real_bits {R : Set (Cantor × Cantor)} (hr : ClosedUnion R) (n : ℕ) :
    ClosedUnion {z : Cantor × Cantor | realDecoder R z.1 z.2 n = true} := by
  let p (z : Cantor × Cantor) :=
    (cantorRow (cantorRow z.1 0) n, cantorRow (cantorRow z.2 1) n)
  have hp : Continuous p :=
    ((continuous_row n).comp ((continuous_row 0).comp continuous_fst)).prodMk
      ((continuous_row n).comp ((continuous_row 1).comp continuous_snd))
  have hbit : {z : Cantor × Cantor | realDecoder R z.1 z.2 n = true} = p ⁻¹' R := by
    ext z
    simp only [Set.mem_ofPred_eq, realDecoder, decide_eq_true_eq, Set.mem_preimage, p]
  obtain ⟨C,hC,he⟩ := hr
  exact ⟨fun k => p ⁻¹' C k, fun k => (hC k).preimage hp, by rw [hbit, he, Set.preimage_iUnion]⟩

/-- A single public array with a fixed relabeling by Cantor space.
This displays the bit tests of the actual Λ-valued decoder. -/
def SquareBits : Prop :=
  ∃ (F : IU.Root.Packing.Array 2 lam Labels) (e : Labels ≃ Cantor)
      (D : Cantor × Cantor → Cantor),
    Measurable D ∧
    (∀ n, ClosedUnion {z : Cantor × Cantor | D z n = true}) ∧
    (∀ x : Square, e (F x) = D (e (x 0),e (x 1))) ∧
    (∀ A : IU.Root.Packing.Array 2 lam Labels, Packing.ArrayReceives A F) ∧
    (∀ t : Cantor × Cantor → Cantor, ∃ p q : Cantor → Cantor,
      ∀ x y, D (p x,q y) = t (x,y))

theorem square_bits (hcont : Cardinal.continuum = lam)
    {R : Set (Cantor × Cantor)} (hr : ClosedUnion R) (hu : Decoder Labels R) :
    SquareBits := by
  obtain ⟨e⟩ := Cardinal.eq.mp (label_card.trans (hcont.symm.trans cantor_cardinal.symm))
  let D (z : Cantor × Cantor) := realDecoder R z.1 z.2
  let F (x : Square) := e.symm (D (e (x 0),e (x 1)))
  refine ⟨F,e,D,realDecoder_measurable R (measurable_closed_union hr), real_bits hr,
    fun _ => e.apply_symm_apply _, ?_, ?_⟩
  · intro A
    let t (z : Labels × Labels) := e (A (Packing.twoRecord z.1 z.2))
    obtain ⟨s,hs⟩ := realDecoder_factors hu t
    refine ⟨fun _ j => e.symm (s j), fun x => ?_⟩
    apply e.injective
    simp only [F,D,e.apply_symm_apply,hs,t,Packing.twoRecord_eta]
  · intro t
    obtain ⟨s,hs⟩ := realDecoder_factors (decoder_restrict hu e.symm.toEmbedding) t
    exact ⟨s,s,hs⟩

theorem regular_lam : lam.IsRegular := by
  simpa only [lam,one_add_one_eq_two] using Cardinal.isRegular_aleph_add_one (1 : Ordinal.{0})

theorem uncountable_lam : ℵ₀ < lam := by
  rw [lam, Cardinal.aleph0_lt_aleph]
  norm_num

theorem nu_lt_lam : nu < lam := by
  rw [nu,lam,Cardinal.aleph_lt_aleph]
  norm_num

theorem lam_lt_theta : lam < theta := by
  rw [lam,theta,Cardinal.aleph_lt_aleph]
  change (↑(2 : ℕ) : Ordinal.{0}) < ↑(3 : ℕ)
  exact Nat.cast_lt.mpr (by decide)

/-- The original two hypotheses, the bit complexity, every variety case
including its external minimum, and the standard Borel hosts in one universe.
All guest sizes below Λ are included in the Borel assertion. -/
def Coexistence : Prop :=
  nu = ℵ_ 1 ∧ lam = ℵ_ 2 ∧ Cardinal.continuum = lam ∧
  (2 : Cardinal.{0}) ^ nu = theta ∧ (2 : Cardinal.{0}) ^ lam = theta ∧
  theta = ℵ_ 3 ∧ lam.IsRegular ∧ ℵ₀ < lam ∧
  HypothesisA lam ∧ HypothesisB lam nu ∧ SquareBits ∧
  Varieties lam theta ∧
  (∀ K : Type, ℵ₀ ≤ #K → #K ≤ lam → Kunen K ∧ BorelHosts K) ∧
  BorelHosts Labels

theorem coexistence_of_binary_test
    (hcont : Cardinal.continuum = lam) (hν : (2 : Cardinal.{0}) ^ nu = theta)
    (hΛ : (2 : Cardinal.{0}) ^ lam = theta) (L : IntervalLadderSystem lam nu)
    {R : Set (Cantor × Cantor)} (hr : ClosedUnion R) (hu : Decoder Labels R) :
    Coexistence := by
  have hs := square_bits hcont hr hu
  have ha : HypothesisA lam := by
    obtain ⟨F,_,_,_,_,_,hF,_⟩ := hs
    exact ⟨by rw [← hcont,Cardinal.continuum_power_aleph0],F,hF⟩
  have hb : HypothesisB lam nu := ⟨Cardinal.aleph0_le_aleph _,nu_lt_lam,
    lam_lt_theta.trans_eq hν.symm,⟨L⟩⟩
  have allB (K : Type) (hk : ℵ₀ ≤ #K) (hl : #K ≤ lam) : Kunen K ∧ BorelHosts K := by
    obtain ⟨e⟩ := (Cardinal.le_def K Labels).mp (hl.trans_eq label_card.symm)
    have hK := decoder_gives_kunen (measurable_closed_union hr) (decoder_restrict hu e)
    exact ⟨hK,borelHosts_of_kunen hk (hl.trans_eq hcont.symm) hK⟩
  exact ⟨rfl,rfl,hcont,hν,hΛ,rfl,regular_lam,uncountable_lam,ha,hb,hs,
    varieties_of_data regular_lam uncountable_lam ha hb hν hΛ,allB,
    (allB Labels (uncountable_lam.le.trans_eq label_card.symm) label_card.le).2⟩


#print axioms square_bits
#print axioms coexistence_of_binary_test
end IU.Model1636
