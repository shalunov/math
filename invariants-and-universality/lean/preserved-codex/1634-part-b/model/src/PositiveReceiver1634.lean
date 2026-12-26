import ModelLink1634
import NamedBits1634
import Mathlib.Data.Fin.VecNotation

/-! §16.3.4(b), projection from the exact §16.3.6 realization.
This module only consumes the ordinary intermediate input of the
provider. The input from the graph extension is kept separate. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
namespace IU1634
open Cardinal Order EastonBV IU1631 IU.Model1636 IU.Root.Ch17.JointGroups
open Borel
variable {B : Type} [CompleteBooleanAlgebra B]

/-- Read the supplied W-name on the nth rows of the two independent
inputs. This fixes one function of two reals before the target varies. -/
def realizedDecoder (W : Name B) : Borel.Decoder B :=
  fun x y => IU1633.readRows (IU1633.Names.test W) ![x,y]

theorem realizedBits {W : Name B} (h : NamedBits W) : namedBits (realizedDecoder W) := by
  intro n
  obtain ⟨D,hsub,hfs,he⟩ := h n
  exact ⟨D,hsub,hfs,fun x y => he ![x,y]⟩

theorem realizedTargets {W : Name B} (h : RealTargets W) :
    covers lam (realizedDecoder W) = ⊤ := by
  refine top_unique (le_iInf fun a => ?_)
  obtain ⟨f,hf⟩ := h (fun x => a (x 0) (x 1))
  refine le_iSup_of_le (f 0) (le_iSup_of_le (f 1) (le_iInf fun i => le_iInf fun j => ?_))
  have he : (fun k => f k (axis k ![i,j])) = ![f 0 i, f 1 j] := by
    funext k
    fin_cases k <;> rfl
  have hh := hf ![i,j]
  rw [he] at hh
  change a i j = realizedDecoder W (f 0 i) (f 1 j) at hh
  rw [hh]
  exact Borel.eq_refl _

/-- The arithmetic, real-valued universal decoder on all input pairs,
and W-name of every Fσ bit-one set belong to a common algebra. -/
structure PositiveCase (B : Type) [CompleteBooleanAlgebra B] (W : Name B) : Prop where
  realized : Realized W
  continuum : Power B ℵ₀ (ℵ_ 2)
  subsets : Power B (ℵ_ 1) (ℵ_ 3)
  higher : Power B (ℵ_ 2) (ℵ_ 3)
  tests : namedBits (realizedDecoder W)
  indexed : universal (ℵ_ 2) (realizedDecoder W) = ⊤
  real : realUniversal (realizedDecoder W) = ⊤

theorem positiveCase [Nontrivial B] (ch : Cardinal.continuum = nu)
    {W : Name B} (h : Realized W) : PositiveCase B W := by
  have hp := countable_power_of_ch ch
  obtain ⟨hc,hd,hn,hh,hν,hΛ,_,_,_,hb,hr,_⟩ := show Realized W from h
  have ht := realizedBits hb
  have hu : universal lam (realizedDecoder W) = ⊤ := by
    rw [universal,namedBits_respects _ ht,realizedTargets hr,inf_top_eq]
  have hp0 := realizedPower uncountable_lam.le hp hc hd hn
  have h3 := uncountable_lam.trans lam_lt_theta
  exact ⟨h,hp0,finalPower h3.le hν (hh _ h3),finalPower h3.le hΛ (hh _ h3),ht,hu,
    (allRealsAlephTwo hp0 _).symm.trans hu⟩

/-- This consumes exactly the provider's ordinary realization input.
The hypotheses here belong to the intermediate universe. -/
theorem positiveReceiver {L : IntervalLadderSystem lam nu} (hi : Intermediate Prop L) :
    ∃ (B : Type) (_ : CompleteBooleanAlgebra B) (_ : Nontrivial B) (W : Name B),
      PositiveCase B W ∧ GuessTruth B L := by
  have ch := two_power_aleph0.symm.trans (prop_power hi.1)
  obtain ⟨B,inst,nt,W,hw,_,hg⟩ := receive_realization hi
  exact ⟨B,inst,nt,W,positiveCase ch hw,hg⟩

/-- The named bit tests are also Borel in the very code language
excluded in the Cohen comparison. -/
theorem positiveBorel {W : Name B} (hp : PositiveCase B W) : allBorel B = ⊤ :=
  top_unique (le_iSup_of_le (realizedDecoder W)
    (le_inf (le_iInf fun n => (namedBits_borel _ hp.tests n).ge) hp.real.ge))

/-- The provider's final two-valued application. This statement has
ordinary functions on Cantor space and literal countable unions of
closed sets. It uses no evaluation map out of a forcing algebra. -/
theorem ordinaryPositiveReceiver {L : IntervalLadderSystem lam nu} (hf : FinalData Prop L) :
    Cardinal.continuum.{0} = ℵ_ 2 ∧ (2 : Cardinal.{0}) ^ (ℵ_ 1) = ℵ_ 3 ∧
    (2 : Cardinal.{0}) ^ (ℵ_ 2) = ℵ_ 3 ∧
    ∃ D : (ℕ → Bool) × (ℕ → Bool) → (ℕ → Bool),
      (∀ n, ∃ C : ℕ → Set ((ℕ → Bool) × (ℕ → Bool)), (∀ m, IsClosed (C m)) ∧
        {z | D z n = true} = ⋃ m, C m) ∧
      ∀ a : (ℕ → Bool) × (ℕ → Bool) → (ℕ → Bool), ∃ f g : (ℕ → Bool) → (ℕ → Bool),
        ∀ x y, D (f x,g y) = a (x,y) := by
  obtain ⟨_,_,hc,hν,hΛ,_,_,_,_,_,hs,_⟩ := receive_hosts hf
  obtain ⟨_,_,D,_,hd,_,_,hu⟩ := hs
  exact ⟨hc,hν,hΛ,D,hd,hu⟩

end IU1634
end
#print axioms IU1634.realizedDecoder
#print axioms IU1634.positiveCase
#print axioms IU1634.positiveReceiver
#print axioms IU1634.positiveBorel
#print axioms IU1634.ordinaryPositiveReceiver
