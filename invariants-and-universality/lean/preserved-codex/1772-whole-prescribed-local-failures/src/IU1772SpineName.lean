import IU1772SpineHeights
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Spines
open IUActualGroundForcing ZFSet Thin
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


def eventTest (W : Space M) :
    Test (vars M) (fun v => ∃ F ∈ M, SequenceOn (v 1) (v 2) F ∧ v 0 ∈ F) :=
  ((sequenceTest W (arg M 1).up (arg M 2).up Slot.new).and
    (Test.mem (arg M 0).up Slot.new)).ex

variable (P : InternalForcing M) (B : GroundZF M) (ht : t ∈ M) (Z : Code P)
local notation "pars" => Code.args (Code.old B P ht) Z
def traceEvents := events P (prod t t) pars (eventTest (ground_space P B)).code

theorem event_read {G : Set P.Conditions} (hG : Generic P G) (hx : x ∈ prod t t) :
    (∃ p ∈ G, pair x p.val ∈ (traceEvents P B ht Z)) ↔
      ∃ F ∈ extension P G, SequenceOn t (Z.get G) F ∧ x ∈ F := by
  let W := generic_space B hG
  have h := (ground_space P B).prod ht ht
  have hw := Code.args_names (Code.old B P ht) Z
  have u := ground_subset_extension P (B.basic.checkFragment P) hG (P.down h hx)
  have v : Params (extension P G) (push x (fun k => val P G (pars k))) :=
    Params.cons (fun k => (mem_extension P G _).mpr ⟨_,(hw k).1,(hw k).2,rfl⟩) u
  refine (events_read P B h hw _ hG hx).trans (((eventTest W).sound _ v).trans ?_)
  change (∃ F ∈ extension P G, SequenceOn ((Code.old B P ht).get G) (Z.get G) F ∧ x ∈ F) ↔ _
  rw [Code.old_get B ht hG]

theorem sequence_name :
    ∃ Y : Code P, ReadsTable P (traceEvents P B ht Z) Y ∧ ∀ G : Set P.Conditions, Generic P G →
      Regular (extension P G) t → Indexed (extension P G) t →
      Z.get G ⊆ t → High t (Z.get G) → SequenceOn t (Z.get G) (Y.get G) := by
  have h := (ground_space P B).prod ht ht
  have hw := Code.args_names (Code.old B P ht) Z
  obtain ⟨Y,read⟩ := reify P B h (events_mem P B h hw (eventTest (ground_space P B)).code) rel_sub
  refine ⟨Y,read,?_⟩
  intro G g rt it sub high
  obtain ⟨F,m,s⟩ := sequence_exists (generic_space B g) it rt (Z.mem G) sub high
  have eq : Y.get G = F := by
    refine ZFSet.ext fun x => (read g x).trans ⟨?_,?_⟩
    · intro k
      obtain ⟨p,hp,l⟩ := k
      have u := (rel_pair.mp l).1
      obtain ⟨f,_,r,w⟩ := (event_read P B ht Z g u).mp ⟨p,hp,l⟩
      exact sequence_unique rt.1.1 r s ▸ w
    intro k
    exact (event_read P B ht Z g (s.1.1 k)).mpr ⟨F,m,s,k⟩
  rw [eq]
  exact s

end MixedBV.Ground.Relative.Native.Signed.Fusion.Spines
end
