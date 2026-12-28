import IU1772UniformityNames
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

set_option maxRecDepth 5000 in
theorem event (B : GroundZF M) (hO : O ∈ M) (o : Digits O) (hC : C ∈ M)
    (hn : n ∈ M) (ht : t ∈ M) (hX : X ∈ M) (hj : j ∈ M)
    (hχ : χ ∈ M) (hV : V ∈ M) (hJ : J ∈ M) (hs : s ∈ M) (U T D : Code P) :
    ∃ A : Code P, ∀ G : Set P.Conditions, Generic P G → ∀ x,
      x ∈ A.get G ↔ x ∈ U.get G ∧ InBest (extension P G) O C n t (U.get G) X (T.get G) j χ V (D.get G) J s x := by
  let v := pushName (Code.old B P hO) (pushName (Code.old B P hC) (pushName (Code.old B P hn) (pushName (Code.old B P ht) (pushName U (pushName (Code.old B P hX) (pushName T (pushName (Code.old B P hj) (pushName (Code.old B P hχ) (pushName (Code.old B P hV) (pushName D (pushName (Code.old B P hJ) (pushName (Code.old B P hs) (numbers B P)))))))))))))
  have hv : Names P v :=
    pushes (Code.old B P hO) (pushes (Code.old B P hC) (pushes (Code.old B P hn) (pushes (Code.old B P ht) (pushes U (pushes (Code.old B P hX) (pushes T (pushes (Code.old B P hj) (pushes (Code.old B P hχ) (pushes (Code.old B P hV) (pushes D (pushes (Code.old B P hJ) (pushes (Code.old B P hs) (numbers_names B P hO o)))))))))))))
  obtain ⟨A,p⟩ := named_selection B hO o U hv
  refine ⟨A,?_⟩
  intro G gen x
  have m : Params (extension P G) (readArgs P G v) :=
    fun i => (mem_extension P G _).mpr ⟨_,(hv i).1,(hv i).2,rfl⟩
  have e : readArgs P G v = inputs O C n t (U.get G) X (T.get G) j χ V (D.get G) J s := by
    simp only [v,args_push,Code.old_get B _ gen,numbers_read B gen]
    rfl
  rw [p G gen x,e]
  rw [e] at m
  exact and_congr_right fun k => selection_spec (ground_space P B) hO o (generic_space B gen) m
    ((generic_space B gen).down (U.mem G) k)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
end
