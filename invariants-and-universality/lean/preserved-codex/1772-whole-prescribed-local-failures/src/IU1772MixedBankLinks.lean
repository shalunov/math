import IU1772MixedBankForm
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.MixedBank
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Link (U A R i j : ZFSet.{u}) (P : InternalForcing M) :=
  (∀ x, x ∈ fiber U A i ↔ ∃ a ∈ P.carrier, x = pair j a) ∧
    ∀ a ∈ P.carrier, ∀ c ∈ P.carrier, AtLe R i (pair j a) (pair j c) ↔ pair a c ∈ P.orderCode

variable (b₀ : Bank M D U A R) (km : K ∈ M)
local notation "U₁" => rangeSet D U K
local notation "A₁" => domain M D U A S F K
local notation "R₁" => order M D U R S F K
include km in
theorem stopped (hi : i ∈ D) (si : i ∈ S) : Link U₁ A₁ R₁ i D (b₀.site hi) := by
  have h (x) (m : x ∈ (b₀.site hi).carrier) : pair D x ∈ U₁ :=
    mem_union.mpr (.inl (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,(fiber_iff.mp m).1⟩))
  constructor
  · intro x
    rw [fiber_iff,domain,rel_pair,Permit]
    constructor
    · rintro ⟨_,_,_,⟨_,a,ha,rfl,m⟩|⟨no,_⟩⟩
      · exact ⟨_,fiber_iff.mpr ⟨ha,m⟩,rfl⟩
      exact (no si).elim
    rintro ⟨a,m,rfl⟩
    have v := fiber_iff.mp m
    exact ⟨h a m,hi,h a m,.inl ⟨si,a,v.1,rfl,v.2⟩⟩
  intro a m c k
  have W := b₀.space
  rw [order_iff b₀ km hi (h a m) (h c k),Strong,
    cmp_iff b₀.dom (W.down (b₀.site hi).carrier_mem m) b₀.dom (W.down (b₀.site hi).carrier_mem k)]
  exact ⟨fun p => rel_pair.mpr ⟨m,k,(p.resolve_right (fun q => q.1 si)).2⟩,
    fun p => .inl ⟨si,(rel_pair.mp p).2.2⟩⟩

include km b₀ in
theorem continued (hi : i ∈ D) (out : i ∉ S) (P : InternalForcing M)
    (sub : P.carrier ⊆ K) (en : pair i (pair P.carrier P.orderCode) ∈ F)
    (one : ∀ q, pair i q ∈ F → q = pair P.carrier P.orderCode) :
    Link U₁ A₁ R₁ i i P := by
  have h (x) (m : x ∈ P.carrier) : pair i x ∈ U₁ :=
    mem_union.mpr (.inr (pair_mem_prod.mpr ⟨hi,sub m⟩))
  constructor
  · intro x
    rw [fiber_iff,domain,rel_pair,Permit,fixed_at en one]
    constructor
    · exact fun p => (p.2.2.2.resolve_left (fun q => out q.1)).2
    rintro ⟨a,m,rfl⟩
    exact ⟨h a m,hi,h a m,.inr ⟨out,a,m,rfl⟩⟩
  intro a m c k
  have im := b₀.space.down b₀.dom hi
  rw [order_iff b₀ km hi (h a m) (h c k),Strong,
    cmp_iff im (P.down P.carrier_mem m) im (P.down P.carrier_mem k),fixed_at en one]
  exact ⟨fun p => (p.resolve_left (fun q => out q.1)).2,fun p => .inr ⟨out,p⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.MixedBank
end
