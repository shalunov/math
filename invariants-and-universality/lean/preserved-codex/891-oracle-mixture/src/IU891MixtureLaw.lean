import IU891MixtureSampler

/-! A push of the original fair law by the actual sampler on a single
Borel domain of full measure. Transfer both discarded sets back to
the native tape without a pointwise measurability assertion off it. -/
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

def SamplingLaw (b : Real M) (μ D g ν : M.obj) : Prop :=
  IU822Internal.fairCoin μ ∧ Probability μ (bits M) M.omega ∧
    FullOn μ D (bits M) M.omega ∧ MapTo g D (bits M) ∧ ReadsWords g (bits M) M.omega ∧
    (∀ z, M.mem (encode z) D → Get g (encode z) (encode (sample b z))) ∧
    Push μ ν g (bits M) M.omega

theorem sampling_law (ad : AD M) (b : Real M) (coin : IU822Internal.fairCoin μ)
    (prob : Probability μ (bits M) M.omega) : ∃ D g ν, SamplingLaw b μ D g ν := by
  obtain ⟨W,J,_,gw,ww,gj,jp,_⟩ := IU.SmallTests.Pairing.enumerations (zf M) (omega M)
  obtain ⟨back,pair⟩ := projections M
  obtain ⟨hf,eval⟩ := sample_graph b
  obtain ⟨F,hF,rows⟩ := choose_rows (zf M) (omega M) (timed_ad M ad) (graph_cantor M)
    prob (J:=J) (W:=W) ⟨gj,jp⟩ ⟨gw,ww⟩ hf back pair
  obtain ⟨D,g,full,mapped,words,agree⟩ := qualified_rows (zf M) (omega M) prob
    (W:=W) ⟨gw,ww⟩ hf hF rows
  obtain ⟨ν,push⟩ := IU892Transfer.push_exists (zf M) (omega M) prob full mapped words
  refine ⟨D,g,ν,coin,prob,full,mapped,words,?_,push⟩
  intro z zd
  obtain ⟨v,p⟩ := mapped.total zd
  exact hf.single (agree _ _ p) (eval z) ▸ p

theorem SamplingLaw.avoids (law : SamplingLaw b μ D g ν) (ad : AD M)
    (ha : NullBorel ν A (bits M) M.omega) :
    Fair M (fun z => ¬ M.mem (encode (sample b z)) A) := by
  obtain ⟨coin,_,full,mapped,words,eval,push⟩ := law
  obtain ⟨B,pre⟩ := IU892Transfer.pre_exists (zf M) mapped.1 A
  have bb := IU892Transfer.pull_borel (zf M) mapped full.1 words ha.1 pre
  have nb : NullBorel μ B (bits M) M.omega := by
    obtain ⟨ba,r,ar,empty⟩ := ha
    exact ⟨bb,r,(push.2 A B ba pre r).mp ar,empty⟩
  obtain ⟨E,de⟩ := (zf M).diff (bits M) D
  have away := null_borel_to_native M ad μ coin E (full.2 E de)
  apply (away.inter (null_borel_to_native M ad μ coin B nb)).mono
  intro z good hit
  have zd : M.mem (encode z) D :=
    Classical.byContradiction fun n => good.1 ((de _).mpr ⟨bit_mem z,n⟩)
  exact good.2 ((pre _).mpr ⟨_,eval z zd,hit⟩)

end IU891.Timed.Mixture
