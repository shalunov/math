import IU891MixtureLaw
import IU891BudgetOuterNull

/-! The prefix with the first one exactly at e has length e+1, even
for a nonstandard e. Its positive cut prevents any native conull
event of masks from missing the entire cell. -/
open IU823FO IU881 IU881.Freeze
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_decode
  decode decode_encode binary_iff vEncode vDecode)
open IU.SmallTests (MapTo Get Word Probability BorelSet NullBorel OuterNull
  PositiveAt Cylinder DiffSet)
open IU892Transfer (FullOn ReadsWords Push Pre)
noncomputable section
namespace IU891.Timed.Mixture
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {M : Model.{u}} {μ ν A D f g w x y t : M.obj} {e : N M}
variable {b z v : Real M} {Γ : Type u} {Δ : Ctx M Γ} {r s : Γ → Real M}

open IU881.Shift (pre pre_ext pre_same word_eq)
open IU821FO (pow stretch pow_pos zero_stretch)

def mask (e : N M) := Budget.cell (S e) (tag M M.empty e.v)

theorem mask_subset (e : N M) : M.sub (tag M M.empty e.v) (S e).v :=
  tag_sub (fun _ h => (M.empty_spec _ h).elim)

theorem mask_read (e : N M) (z : Real M) :
    M.mem (encode z) (mask e) ↔ Machine.Smallest (fun i : N M => M.mem i.v z.v) e := by
  have single (i : N M) : M.mem i.v (tag M M.empty e.v) ↔ i = e := by
    rw [tag_mem,or_iff_right (M.empty_spec _)]
    exact ⟨N.ext,congrArg N.v⟩
  rw [mask,Budget.cell_mem,and_iff_right (bit_mem z),Budget.traceAt,decode_encode]
  have same := pre_same (S e) z.v
  constructor
  · intro h
    rw [h] at same
    refine ⟨(same e (next e)).mp ((single e).mpr rfl),?_⟩
    intro i hi iz
    exact ne_of_lt hi ((single i).mp ((same i (ltS.mpr (.inr hi))).mpr iz))
  · intro h
    apply word_eq _ (pre_ext _ _).1 (mask_subset e)
    intro i hi
    rw [same i hi,single]
    rcases ltS.mp hi with rfl|l
    · exact iff_of_true h.1 rfl
    · exact iff_of_false (h.2 i l) (ne_of_lt l)

theorem mask_mass (coin : IU822Internal.fairCoin μ) (e : N M) :
    BorelSet (mask e) (bits M) M.omega ∧ ∀ i j : N M,
      PositiveAt μ (mask e) i.v (pow j).v ↔ stretch i (S e) < pow j := by
  obtain ⟨t,ht,cy⟩ := Budget.graph_cell (mask_subset e)
  have hc := graph_cantor M
  exact ⟨(borel_iff hc).mp (as_cylinder hc ⟨_,_,two_binary M,(S e).ok,ht⟩ cy),
    cylinder_mass coin hc (S e) ht cy⟩

theorem good_mask (coin : IU822Internal.fairCoin μ) (prob : Probability μ (bits M) M.omega)
    (e : N M) {p : Real M → Prop} (h : Fair M p) : ∃ z, p z ∧ program z = e := by
  by_contra none
  have away : Fair M (fun z => ¬ M.mem (encode z) (mask e)) := by
    apply h.mono
    intro z hz m
    have first := (mask_read e z).mp m
    exact none ⟨z,hz,program_eq first.1 first.2⟩
  obtain ⟨bm,cut⟩ := mask_mass coin e
  have nu := native_outer_null M μ coin (mask e) bm.1 away
  have zero := (bm.outerNull_iff (zf M) (omega M) prob).mp nu
  exact IU892Transfer.null_avoid prob zero ((cut 0 0).mpr (by rw [zero_stretch]; exact pow_pos 0))

end IU891.Timed.Mixture
