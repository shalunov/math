import IU1083Omission
import IU1083Weave

/-! The order, carrier and strict comparison table use the same
finite-word computation of the Lebesgue null ideal in every model. -/
noncomputable section
namespace IU1083

open IU1082 IUActualGroundForcing ZFSet MeasureTheory PiNat
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical

variable {M N : Z} {c d : Cantor}

open scoped ENNReal

namespace Price

open InvariantsUniversality.Chapter4.Eggleston hiding Cantor

def mass (M : Z) (a : Code) : ℝ≥0∞ := sInf {q | Bracket.Small M a q}

theorem exact_mass (A : Codes M) {a : Code} (ha : a.raw ∈ M) :
    mass M a = fairHaar a.denote := by
  have h : {q | Bracket.Small M a q} = Set.Ioi (fairHaar a.denote) :=
    Set.ext fun q => Bracket.small_iff A.regular ha q
  rw [mass,h]
  apply le_antisymm
  · by_contra! k
    obtain ⟨a,ha,hb⟩ := exists_between k
    exact hb.not_ge (sInf_le (show a ∈ Set.Ioi _ from ha))
  · exact le_sInf fun _ hq => le_of_lt hq

def carrier (M : Z) := M.sep fun p => ∃ a : Code, a.raw = p ∧ mass M a ≠ 0
def relation (M : Z) := pairSep (fun p q => ∃ a b : Code, a.raw = p ∧ b.raw = q ∧
  mass M (a.meet b.neg) = 0) (carrier M) (carrier M)

theorem carrier_eq (A : Codes M) : carrier M = RandomRaw.carrier M := by
  apply ZFSet.ext
  intro p
  rw [carrier,RandomRaw.carrier,mem_sep,mem_sep]
  refine and_congr_right fun hp => exists_congr fun a => and_congr_right fun eq => ?_
  rw [exact_mass A (eq.symm ▸ hp : a.raw ∈ M)]

theorem relation_eq (A : Codes M)
    (meet : ∀ a b : Code, a.raw ∈ M → b.raw ∈ M → (a.meet b).raw ∈ M)
    (neg : ∀ b : Code, b.raw ∈ M → b.neg.raw ∈ M) : relation M = RandomRaw.order M := by
  unfold relation RandomRaw.order
  rw [carrier_eq A]
  apply ZFSet.ext
  intro p
  rw [mem_pairSep,mem_pairSep]
  refine exists_congr fun x => and_congr_right fun hx => exists_congr fun y =>
    and_congr_right fun hy => and_congr_right fun _ => exists_congr fun a => exists_congr fun b =>
      and_congr_right fun ha => and_congr_right fun hb => ?_
  have u : a.raw ∈ M := ha.symm ▸ (mem_sep.mp hx).1
  have v : b.raw ∈ M := hb.symm ▸ (mem_sep.mp hy).1
  rw [exact_mass A (meet a b.neg u (neg b v)),Code.denote_meet,Code.denote]
  rfl

def heavy (M : Z) (a : Code) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (s : Fin n → Bool), Dyadic.number s = k ∧
    (mass M (cylinderCode (List.ofFn s))).toReal / 2 <
      (mass M ((cylinderCode (List.ofFn s)).meet a)).toReal

def table (M L : Z) : Prop :=
  ∀ a : Code, a.raw ∈ carrier M → ∀ n z, pair (pair a.raw (nat n)) z ∈ L ↔
    ∃ k, z = nat (Nat.pair n k) ∧ heavy M a k

theorem heavy_iff (A : Codes M)
    (meet : ∀ a b : Code, a.raw ∈ M → b.raw ∈ M → (a.meet b).raw ∈ M)
    (a : Code) (ha : a.raw ∈ M) (k : ℕ) :
    heavy M a k ↔ Dyadic.majority a.denote k := by
  unfold heavy Dyadic.majority
  refine exists_congr fun n => exists_congr fun s => and_congr_right fun _ => ?_
  have hx : Dyadic.pad s ∈ wordCylinder (List.ofFn s) := by
    apply mem_wordCylinder_iff.mpr
    intro i hi
    simp only [List.length_ofFn] at hi
    simp [Dyadic.pad,hi]
  have e := cylinder_eq_wordCylinder hx
  rw [List.length_ofFn] at e
  rw [exact_mass A (A.cylinder _),exact_mass A (meet _ _ (A.cylinder _) ha),
    Code.denote_meet,cylinder_denote,← e,cantorPrefixObservations_cell]
  rfl

theorem labels (A : Codes M)
    (meet : ∀ a b : Code, a.raw ∈ M → b.raw ∈ M → (a.meet b).raw ∈ M)
    {L} (h : table M L) : RandomRaw.Labels M L := by
  intro p n z
  have hp : (RandomRaw.code p).raw ∈ carrier M := by
    rw [carrier_eq A,RandomRaw.raw]; exact p.property
  have e := h _ hp n z
  simp_rw [heavy_iff A meet _ (RandomRaw.ground p),RandomRaw.raw] at e
  exact e

/-- Internal pointwise recursion and internal mass comparisons agree with
the ambient interpretation. -/
def Agreement (M : Z) : Prop := ∀ a : Code, a.raw ∈ M →
  mass M a = fairHaar a.denote ∧
  ∃ S ∈ M, ∀ x : Cantor, real x ∈ M → (real x ∈ S ↔ x ∈ a.denote)

theorem agree (H : CTM M) (A : Codes M) (T : TraceFragment M) : Agreement M := by
  intro a ha
  refine ⟨exact_mass A ha,?_⟩
  have hg : graph (fun _ => a.raw) ∈ M := by simpa using H.step _ ha _ ha
  obtain ⟨F,hF,t,v,_,k⟩ := T.recursion (fun _ => a) hg
  have hm : v 0 ∈ M := H.random.P.down (H.random.P.down (H.random.P.down hF (k 0))
      (mem_pair.mpr (.inr rfl))) (mem_pair.mpr (.inr rfl))
  rw [t.agree a _ (k 0)] at hm
  exact ⟨_,hm,fun x hx => Square.mem_trace ⟨x,hx⟩ a⟩

end Price

end IU1083
