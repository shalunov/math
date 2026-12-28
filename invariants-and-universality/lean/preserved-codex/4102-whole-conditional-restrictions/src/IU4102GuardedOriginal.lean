import IU4102AllTypeBanks
import IU4102ExtraGuardRoute

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU311Internal IU4101RawPayload
open IU4101BottomBoard IU4101ZeroPrefix Classical
noncomputable section
namespace IU4102.Native
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instRosterMem
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {X Y B T x y f g p q z₀ d v j k i a w I z o e N₀ h c₀ c₁ p₀ p₁ e₀ e₁ q₀ q₁ V₀ V₁ : M.obj}

open IU4101Fusion IU4101LookupPoolAlignment IU4101Chart
variable {θ F₀ : M.obj}

/-- One internal pool and one route. Every chart guard refers to
the actual bottom payloads from that pool. -/
theorem guardedOriginal (s : Setting M) (ad : IU4102.AD M.omega)
    (ht : IU4102.ord θ) (ls : IU4101.MapList s.P.X s.J s.P.a θ F₀) :
    ∃ b : Batch M, ∃ t I z o e N h u v T S J U D D₀ d m,
      Actual s b D₀ ∧
      GlobalAgreement M.omega s.P.a s.L s.W s.P.X s.P.O s.J s.B s.E θ F₀
        t I z o e N h u v T S J U D s.R D₀ (route s b) d m ∧
      GuardedTypes s I z o N F₀ t J (IU4101LookupPoolAlignment.Aligned b.p) := by
  obtain ⟨A₀,G₀,K,Z,F,Y,p,diag⟩ := s.diagram
  have raw : RawObservations M.omega s.P.a s.P.X s.P.O s.P.J s.P.S s.P.z s.P.u s.P.v s.P.t :=
    ⟨s.P.places,s.P.old,s.P.old_rows⟩
  obtain ⟨t,I,z,o,e,N,h,u,v,T,S,J,U,D,phy⟩ := diag.physicalFamily s.P.H s.P.hw ad
    s.trees.height ⟨s.P.I,s.P.index,s.P.one⟩ s.trees.ladders s.tower raw s.zero s.allocation ht ls
  have shared := phy.passages.prefixPassages s.P.H s.trees s.zero s.allocation phy.numbering
    phy.bank phy.chart diag s.trees.ladders s.tower ad phy.classes phy.read ls phy.splices
  obtain ⟨D₀,core,read⟩ := signedCore s.P s.basis phy.numbering phy.bank phy.chart phy.tests
  obtain ⟨G,tg,use'⟩ := phy.allTypeBanks s ad ht ls
  obtain ⟨b,actual,sections⟩ := boardBatch s core tg
  obtain ⟨gr,br',cuts⟩ := all_cuts s b actual
  have br := original_borel s (fun _ _ v => (IU4103.typed gr v).1) br'
  have eq := diag.equivalence (u := s.P.a) (D := s.P.X) (fun _ h' => h') (fun _ h' => h')
  obtain ⟨d,m,rc,desc,images⟩ := phy.agreement.intoRange s.P.H eq phy.classes phy.read read
    gr br cuts phy.disagreement.ranks
  exact ⟨b,t,I,z,o,e,N,h,u,v,T,S,J,U,D,D₀,d,m,actual,⟨phy,shared,core,read,gr,br',cuts,rc,desc,images⟩,use' _ sections⟩

#print axioms guardedOriginal
end IU4102.Native
