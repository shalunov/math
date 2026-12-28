import IU1772StationCodeValue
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

def NumbersFor (M A χ J s : ZFSet.{u}) : Prop :=
  OrdinalSet s ∧ ∃ Y, Pow M (prod (prod χ χ) A) Y ∧ Injects (prod χ Y) s J

include W in
theorem numbers_exist (h : Hyp M D L) (ip : Indexed M A) (ic : Indexed M χ) :
    ∃ s ∈ M, ∃ J ∈ M, NumbersFor M A χ J s := by
  have ib := Indexed.product W h (Indexed.product W h ic ic) ip
  obtain ⟨Z,p⟩ := W.power ib.1
  obtain ⟨_,s,sm,si,J,jm,idx⟩ := Indexed.product W h ic (Indexed.power W h ib p)
  exact ⟨s,sm,J,jm,si.1.1,Z,p,idx⟩

theorem table_read (g : Generic P G) (Z : Code P) (rd : ReadsTable P R Z)
    (sub : R ⊆ prod H P.carrier) :
    Z.get G ⊆ H ∧ Relative.Reads H (filterSet P G) R (Z.get G) := by
  refine ⟨?_,?_⟩
  · intro x u
    obtain ⟨a,_,m⟩ := (rd g _).mp u
    exact (pair_mem_prod.mp (sub m)).1
  intro x _
  rw [rd g]
  constructor
  · rintro ⟨q,u,m⟩
    exact ⟨q.val,mem_range.mpr ⟨⟨q,u⟩,rfl⟩,m⟩
  rintro ⟨q,v,k⟩
  obtain ⟨a,rfl⟩ := mem_range.mp v
  exact ⟨a.val,a.property,k⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.StationCode
end
