import IU1772CeilingCodes
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Q Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}


theorem replacement_iff (W : Space N) (cm : χ ∈ N) (oc : OrdinalSet χ)
    (q : Pow N (prod χ χ) Y) :
    CheckFormula.Replace N (Point N χ) ↔ sectionH N χ ∈ N := by
  constructor
  · intro rep
    obtain ⟨V,m,h⟩ := rep _ (valid_mem W cm q.1) (fun _ k => total_codes oc k)
    refine (bound_iff W cm oc q).mp ⟨V,m,?_⟩
    intro z k
    obtain ⟨x,xm,p⟩ := (mem_sep.mp k).2
    exact ⟨x,(h _ xm).mpr ⟨z,k,p⟩,p⟩
  intro m a am _
  have v := two cm am
  let T := ZFSet.sep (fun x => ∃ z ∈ a, Point N χ z x) (sectionH N χ)
  have tm : T ∈ N := sep_mem W m v _ (Test.someIn W (parameter v 1)
    (pointTest W (parameter v 0).up Slot.new input.up))
  exact ⟨T,tm,fun _ _ => mem_sep.trans ⟨And.right,fun h => ⟨by
    obtain ⟨_,_,p⟩ := h
    exact point_small W oc p,h⟩⟩⟩

def decoding (N χ Y : ZFSet.{u}) :=
  pairSep (Point N χ) (valid N χ Y) (sectionH N χ)

theorem decoding_read (W : Space N) (oc : OrdinalSet χ) :
    pair z x ∈ decoding N χ Y ↔ z ∈ valid N χ Y ∧ Point N χ z x :=
  rel_pair.trans ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,point_small W oc h.2,h.2⟩⟩

theorem decoding_onto (W : Space N) (cm : χ ∈ N) (oc : OrdinalSet χ)
    (q : Pow N (prod χ χ) Y) :
    IsFunc (valid N χ Y) (sectionH N χ) (decoding N χ Y) ∧
    ∀ x ∈ sectionH N χ, ∃ z ∈ valid N χ Y, pair z x ∈ decoding N χ Y := by
  refine ⟨⟨rel_sub,?_⟩,?_⟩
  · intro z k
    obtain ⟨x,_,p⟩ := (mem_sep.mp k).2
    exact ⟨x,(decoding_read W oc).mpr ⟨k,p⟩,fun _ l =>
      point_single oc ((decoding_read W oc).mp l).2 p⟩
  intro x h
  obtain ⟨z,k,p⟩ := represent W cm oc q h
  exact ⟨z,k,(decoding_read W oc).mpr ⟨k,p⟩⟩

theorem decoded_index (W : Space N) (cm : χ ∈ N) (oc : OrdinalSet χ)
    (q : Pow N (prod χ χ) Y) (idx : Indexed N (valid N χ Y)) (m : sectionH N χ ∈ N) :
    decoding N χ Y ∈ N ∧ Indexed N (sectionH N χ) := by
  have v := two cm m
  have dm : decoding N χ Y ∈ N := relation W idx.1 m v _
    (pointTest W (parameter v 0).up.up Slot.new.up Slot.new)
  let R := pairSep (fun x z => Point N χ z x) (sectionH N χ) (valid N χ Y)
  have rm : R ∈ N := relation W m idx.1 v _
    (pointTest W (parameter v 0).up.up Slot.new Slot.new.up)
  have j : Below N (sectionH N χ) (valid N χ Y) := by
    refine thin_relation W m idx rm ?_ ?_
    · intro x h
      obtain ⟨z,k,p⟩ := represent W cm oc q h
      exact ⟨z,k,rel_pair.mpr ⟨h,k,p⟩⟩
    exact fun _ _ _ p l => point_single oc (rel_pair.mp p).2.2 (rel_pair.mp l).2.2
  obtain ⟨k,s,sm,i,b⟩ := idx
  exact ⟨dm,m,s,sm,i,compose_injections W m k sm j b⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
end
