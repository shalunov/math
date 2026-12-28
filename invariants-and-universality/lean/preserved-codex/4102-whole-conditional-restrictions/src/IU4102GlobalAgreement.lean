import IU4102PrefixPassages
import IU4102DiagramCore
import IU4101ChartRawCriterion
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u

/-- The same graph serves every observer and preserves and reflects all cuts.
The implication for an arbitrary observer here is the agreement direction. -/
structure GlobalAgreement {V : Type u} [Membership V V]
    (w a L W X O R B E θ F₀ t I z o e N h u v T S J U D A D₀ r d m : V) : Prop where
  physical : PhysicalFamily w a L W X O R B E θ F₀ t I z o e N h u v T S J U D
  shared : PrefixPassages w a L W X O R B E I z o N θ F₀ t T S h u v J U D
  core : Core w X A D₀
  domain : ∀ x, x ∈ D₀ ↔ x ∈ X ∧ Passes w U x
  range : graph r (el X) (el D₀)
  signed : Borel w A A r
  exact : ∀ b, le b a → ∀ x y u v, val r x u → val r y v →
    (meet R b x y ↔ meet R b u v)
  recoded : RecodedClasses w a X O R r d
  injection : InducedInjection X R a d m
  agree : PositiveImage X R a F₀ J m

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101Fusion
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem originalAgreement {M : Model.{u}} (s : Setting M) (ad : AD M.omega)
    {θ F₀ : M.obj} (ht : ord θ) (ls : MapList s.P.X s.J s.P.a θ F₀) :
    ∃ t I z o e N h u v T S J U D D₀ r d m,
      GlobalAgreement M.omega s.P.a s.L s.W s.P.X s.P.O s.J s.B s.E θ F₀
        t I z o e N h u v T S J U D s.R D₀ r d m := by
  obtain ⟨A₀,G₀,K,Z,F,Y,p,diag⟩ := s.diagram
  have raw : RawObservations M.omega s.P.a s.P.X s.P.O s.P.J s.P.S s.P.z s.P.u s.P.v s.P.t :=
    ⟨s.P.places,s.P.old,s.P.old_rows⟩
  obtain ⟨t,I,z,o,e,N,h,u,v,T,S,J,U,D,phy⟩ := diag.physicalFamily s.P.H s.P.hw ad
    s.trees.height ⟨s.P.I,s.P.index,s.P.one⟩ s.trees.ladders s.tower raw s.zero s.allocation ht ls
  have shared := phy.passages.prefixPassages s.P.H s.trees s.zero s.allocation phy.numbering
    phy.bank phy.chart diag s.trees.ladders s.tower ad phy.classes phy.read ls phy.splices
  obtain ⟨D₀,core,read⟩ := signedCore s.P s.basis phy.numbering phy.bank phy.chart phy.tests
  obtain ⟨r,gr,br,br',cuts⟩ := IU4101Chart.original_range s core
  have eq := diag.equivalence (u := s.P.a) (D := s.P.X) (fun _ h' => h') (fun _ h' => h')
  obtain ⟨d,m,rc,desc,images⟩ := phy.agreement.intoRange s.P.H eq phy.classes phy.read read
    gr br cuts phy.disagreement.ranks
  exact ⟨t,I,z,o,e,N,h,u,v,T,S,J,U,D,D₀,r,d,m,phy,shared,core,read,gr,br',cuts,rc,desc,images⟩

#print axioms originalAgreement
end IU4102.Native
