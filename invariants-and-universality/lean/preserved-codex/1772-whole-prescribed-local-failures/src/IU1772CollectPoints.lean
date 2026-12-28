import IU1772CollectFormulas
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Collect
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}


def UniformBound (P : InternalForcing M) (χ A : ZFSet.{u}) :=
  ∀ G : Set P.Conditions, Generic P G → ∀ Y, Pow (extension P G) (prod χ χ) Y →
    ∀ z ∈ valid (extension P G) χ Y, ∃ σ ∈ A, Ceiling.Point (extension P G) χ z (val P G σ)

theorem point_reservoir (B : GroundZF M) (h : CollectionZF M)
    (P : InternalForcing M) (cm : χ ∈ M) :
    ∃ A ∈ M, ClosedNames P.carrier A ∧ UniformBound P χ A := by
  let k := Code.old B P cm
  let y := Code.power B (Code.cross B k k)
  let a := Code.cross B k y
  let v := fun _ : Nat => k.raw
  have hv : Names P v := fun _ => ⟨k.inside,k.hereditary⟩
  let W := ground_space P B
  obtain ⟨A,am,c,hc⟩ := reservoir B h a (pointCode W) hv
  refine ⟨A,am,c,?_⟩
  intro G gen Y q z l
  let V₀ := generic_space B gen
  have kg : k.get G = χ := Code.old_get B cm gen
  have q' := Code.power_get B (Code.cross B k k) gen
  rw [Code.cross_get B k k gen,kg] at q'
  have yg : y.get G = Y := ZFSet.ext fun x => (q'.2 x).trans (q.2 x).symm
  have ag : a.get G = prod χ Y := by rw [show a = Code.cross B k y from rfl,
    Code.cross_get B k y gen,kg,yg]
  obtain ⟨d,x,xm,b⟩ := mem_sep.mp l
  have za : z ∈ a.get G := ag.symm ▸ d
  have zm := V₀.down (a.mem G) za
  have args : Params (extension P G) (readArgs P G v) := fun _ => k.mem G
  have eq (x) (mx : x ∈ extension P G) :
      Holds (extension P G) (push x (push z (readArgs P G v))) (pointCode W) ↔
        Ceiling.Point (extension P G) χ z x := by
    rw [point_spec W V₀ ((args.cons zm).cons mx)]
    change Ceiling.Point (extension P G) (k.get G) z x ↔ _
    rw [kg]
  obtain ⟨σ,sa,j⟩ := hc G gen z za ⟨x,xm,(eq x xm).mpr b⟩
  exact ⟨σ,sa,(eq _ ((mem_extension P G _).mpr
    ⟨σ,P.down am sa,closed_sound P c sa,rfl⟩)).mp j⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Collect
end
