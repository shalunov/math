import IU1772EastonNames
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Easton
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem subset_lift {P Q : InternalForcing M} (B : GroundZF M)
    {G : Set P.Conditions} {J₁ : Set Q.Conditions} (g : Generic P G) (j₁ : Generic Q J₁)
    (fm : filterSet Q J₁ ∈ extension P G) (xm : X ∈ M) (ym : Y ∈ extension Q J₁) (s : Y ⊆ X) :
    Y ∈ extension P G := by
  have a := ground_subset_extension P (B.basic.checkFragment P) g
  obtain ⟨R,m,sub,d⟩ := reading Q B j₁ xm ym
  obtain ⟨Z,k,l,r⟩ := reader_exists (generic_space B g) (a xm) fm (a m)
  suffices Z = Y from this ▸ k
  apply Reads.unique l s r
  intro x u
  rw [d x u]
  constructor
  · rintro ⟨p,v,w⟩
    exact ⟨_,(mem_filterSet Q J₁ p).mpr v,w⟩
  rintro ⟨p,v,w⟩
  have h := (pair_mem_prod.mp (sub w)).2
  exact ⟨⟨p,h⟩,(mem_filterSet Q J₁ ⟨p,h⟩).mp v,w⟩

variable (b₀ : Bank M D U A R) (hm : H ∈ M) (hs : H ⊆ D)
local notation "P₀" => Bank.forcing b₀
local notation "Q₀" => Bank.left b₀ hm hs
local notation "T₀" => Bank.right b₀ hm
local notation "h₀" => Bank.project b₀ hm hs
local notation "t₀" => Bank.project b₀ (diff_mem (Bank.space b₀) (Bank.dom b₀) hm)
  (fun _ a => And.left (mem_sdiff.mp a))
local notation "C₀" => InternalForcing.carrier P₀
local notation "O₀" => InternalForcing.orderCode P₀
local notation "Q₁" => InternalForcing.carrier Q₀
local notation "Q₂" => InternalForcing.orderCode Q₀
local notation "T₁" => InternalForcing.carrier T₀
variable (B : GroundZF M)
include B in
theorem cut_filter {G : Set (P₀).Conditions} (g : Generic P₀ G) :
    filterSet Q₀ (h₀ '' G) ∈ extension P₀ G := by
  have W := b₀.space
  let Z := pairSep (fun q p => q = part H U p) Q₁ C₀
  have v := two hm b₀.res
  have m : Z ∈ M := relation W (Q₀).carrier_mem (P₀).carrier_mem v _
    (partTest W (parameter v 0).up.up (parameter v 1).up.up Slot.new Slot.new.up)
  obtain ⟨x,r⟩ := reify P₀ B (Q₀).carrier_mem m rel_sub
  suffices x.get G = filterSet Q₀ (h₀ '' G) from this ▸ x.mem G
  apply ZFSet.ext
  intro y
  rw [r g]
  constructor
  · rintro ⟨p,u,k⟩
    obtain ⟨_,_,e⟩ := rel_pair.mp k
    change y = (h₀ p).val at e
    subst y
    exact (mem_filterSet Q₀ _ (h₀ p)).mpr ⟨p,u,rfl⟩
  intro k
  rw [filterSet,mem_range] at k
  obtain ⟨z,rfl⟩ := k
  obtain ⟨p,w,e⟩ := z.property
  exact ⟨p,w,rel_pair.mpr ⟨z.val.property,p.property,(congrArg Subtype.val e).symm⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Easton
end
