import IU1772MixedBankCodes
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
variable (b₀ : Bank M D U A R)
include b₀

theorem range_mem (km : K ∈ M) : rangeSet D U K ∈ M :=
  b₀.space.union (b₀.space.prod (singleton_mem b₀.space b₀.dom) b₀.res) (b₀.space.prod b₀.dom km)

theorem domain_mem (sm : S ∈ M) (fm : F ∈ M) (km : K ∈ M) : domain M D U A S F K ∈ M := by
  have W := b₀.space
  have v := (((two sm fm).cons b₀.allowed).cons b₀.res).cons b₀.dom
  exact relation W b₀.dom (range_mem b₀ km) v _
    (permitTest W (parameter v 0).up.up (parameter v 1).up.up (parameter v 2).up.up
      (parameter v 3).up.up (parameter v 4).up.up Slot.new.up Slot.new)

theorem order_mem (sm : S ∈ M) (fm : F ∈ M) (km : K ∈ M) : order M D U R S F K ∈ M := by
  have W := b₀.space
  have v := (two sm fm).cons b₀.leBank
  have m := range_mem b₀ km
  exact relation W b₀.dom (W.prod m m) v _
    (splitTest W (ctx := (root M _).more.more) Slot.new (fun w => Strong M R S F w.2.1)
      (strongTest W (parameter v 0).up.up.up.up (parameter v 1).up.up.up.up
        (parameter v 2).up.up.up.up Slot.new.up.up.up Slot.new.up Slot.new))

theorem order_iff (km : K ∈ M) (hi : i ∈ D) (hx : x ∈ rangeSet D U K) (hy : y ∈ rangeSet D U K) :
    AtLe (order M D U R S F K) i x y ↔ Strong M R S F i x y := by
  have m := range_mem b₀ km
  rw [AtLe,order,rel_pair,split_iff,and_iff_right hi,and_iff_right (pair_mem_prod.mpr ⟨hx,hy⟩),
    and_iff_right (b₀.space.down m hx),and_iff_right (b₀.space.down m hy)]

omit b₀ in
theorem fixed_at {P : InternalForcing M} {p : ZFSet.{u} → ZFSet.{u} → Prop}
    (entry : pair i (pair P.carrier P.orderCode) ∈ F)
    (one : ∀ q, pair i q ∈ F → q = pair P.carrier P.orderCode) :
    FromSite M F i p ↔ p P.carrier P.orderCode := by
  constructor
  · rintro ⟨C,_,O,_,h,k⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (one _ h)
    exact k
  exact fun h => ⟨_,P.carrier_mem,_,P.order_mem,entry,h⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.MixedBank
end
