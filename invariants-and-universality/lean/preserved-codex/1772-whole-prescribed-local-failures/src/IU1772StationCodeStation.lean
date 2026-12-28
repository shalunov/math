import IU1772StationCodePack
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.StationCode
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}
variable (W : Space M) (B : GroundZF M)
variable (o : Digits O) (Om : O ∈ M) (Cm : C ∈ M) (nm : n ∈ M) (tm : t ∈ M) (Xm : X ∈ M) (jm : j ∈ M) (χm : χ ∈ M)
variable (Jm : J ∈ M) (sm : s ∈ M) (Hm : H ∈ M) (Rm : R ∈ M)

include B Cm nm tm Xm jm χm Jm sm Hm Rm in
theorem indexed_station (P : InternalForcing M) (col : CollectionZF M)
    (ns : NumbersFor M P.carrier χ J s) (oc : OrdinalSet χ)
    (Z : Code P) (rd : ReadsTable P R Z) (sub : R ⊆ prod H P.carrier) :
    let St := Statement W (code W Om o) P.carrier P.orderCode O C n t X j χ (prod χ χ) J s H R
    (∃ F ∈ M, St F) ∧
    ∀ F, ∀ fm : F ∈ M, ∀ d : St F, ∀ G : Set P.Conditions, Generic P G →
      let N := extension P G
      let U := sectionH N χ
      let q := Quality N O C n t U (insert (filterSet P G) X) (Z.get G) j
      let a := (indexed W B fm (P := P) d).get G
      U ∈ N → (∃ A ∈ U, q A) → a ∈ U ∧ q a := by
  intro St
  have Vm := W.prod χm χm
  refine ⟨exists_statement W B o Om Cm nm tm Xm jm χm Vm Jm sm Hm Rm P col,?_⟩
  intro F fm d G g N U q a m ex
  obtain ⟨os,Y,pc,ix⟩ := ns
  have r := table_read g Z rd sub
  exact statement_value W B o Om Cm nm tm Xm jm χm Vm Jm sm Hm Rm fm d g m (Z.mem G) r.1 r.2 pc rfl oc os ix ex
end MixedBV.Ground.Relative.Native.Signed.Fusion.StationCode
end
