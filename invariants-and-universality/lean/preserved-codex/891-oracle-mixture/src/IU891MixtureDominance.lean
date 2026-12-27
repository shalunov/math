import IU891MixtureMask

/-! The index is chosen from a fair independent mask. A null event
for the single pushed law pulls back to a conull avoidance event
for each literal program section, with the parameter b unchanged. -/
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

theorem SamplingLaw.dominates (law : SamplingLaw b μ D g ν) (ad : AD M)
    (e : N M) (A : M.obj) (h : NullBorel ν A (bits M) M.omega) :
    Fair M (fun z => ¬ M.mem (encode (downReal M (join b z) e)) A) := by
  let p := fun mask tape : Real M => ¬ M.mem (encode (run b mask tape)) A
  have dp : binaryD p := fun u v => ((vEncode (runV b u v)).mem (V.const A)).neg
  have all : joint p := law.avoids ad h
  have sections := (fubini ad dp).mp all
  obtain ⟨z,hz,read⟩ := good_mask law.1 law.2.1 e sections
  change Fair M (fun v => ¬ M.mem (encode (downReal M (join b v) (program z))) A) at hz
  rwa [read] at hz

/-- The sampler, domain and output law are fixed before any index
or null event is supplied. The law records the actual graph reads. -/
theorem oracle_mixture_law (ad : AD M) (b : Real M) :
    ∃ μ D g ν : M.obj, SamplingLaw b μ D g ν ∧
      ∀ (e : N M) (A : M.obj), NullBorel ν A (bits M) M.omega →
        Fair M (fun z => ¬ M.mem (encode (downReal M (join b z) e)) A) := by
  obtain ⟨μ,coin,prob⟩ := fair_law ad
  obtain ⟨D,g,ν,law⟩ := sampling_law ad b coin prob
  exact ⟨μ,D,g,ν,law,law.dominates ad⟩

theorem oracle_mixture (ad : IU823FO.AD M) (b : Real M) :
    ∃ ν : M.obj, Probability ν (bits M) M.omega ∧
      ∀ (e : N M) (A : M.obj), NullBorel ν A (bits M) M.omega →
        IU881.Fair M (fun z => ¬ M.mem (encode (IU881.downReal M (join b z) e)) A) := by
  obtain ⟨_,_,_,ν,⟨_,_,_,_,_,_,push⟩,dom⟩ := oracle_mixture_law ad b
  exact ⟨ν,push.1,dom⟩

end IU891.Timed.Mixture
