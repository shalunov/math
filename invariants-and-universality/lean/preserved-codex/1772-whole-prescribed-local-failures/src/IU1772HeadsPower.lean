import IU1772HeadsCount
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Heads
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem infinite_square (W : Space M) (h : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (am : a ∈ M) (ia : Infinite M a) : Below M (prod a a) a := by
  obtain ⟨inf,reg⟩ := omega W om o
  have ix := self_index W om inf
  have sq := shell_bound W h ix inf.1 (omega_high o) (fun _ k => small_square W h ix reg k)
  exact large_square W h om o ix inf.1 (fun _ l => l) sq (self_index W am ia)
    ia.1.1 (digits_sub o ia)

theorem next_unique (a : Next M n t) (b : Next M n e) : t = e :=
  ZFSet.ext fun _ => ⟨fun k => next_below b.2.1 a b.1 k,fun k => next_below a.2.1 b a.1 k⟩

variable (b₀ : Bank M H U A R)
theorem power_count (h : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (iu : Indexed M U) (am : a ∈ M) (ia : Infinite M a) (ab : Next M a b)
    (sub : H ⊆ a) (all : ∀ i ∈ H, Below M (fiber U A i) a) :
    Below M b₀.forcing.carrier b := by
  have W := b₀.space
  obtain ⟨s,sm,nx,_,Y,po,w,_⟩ := step_power W h am ia
  have e := next_unique ab nx
  subst s
  have z := self_index W am ia
  have di := Indexed.sub W z b₀.dom sub
  have m := Indexed.product W h di z
  obtain ⟨K,p⟩ := W.power m.1
  have c := count b₀ h iu z all (Indexed.power W h m p)
    (fun _ q f => (p.2 _).mpr ⟨q,f.1⟩)
  have v : Fits M a H := ⟨b₀.dom,identity_below W b₀.dom sub⟩
  have k := v.prod W am (infinite_square W h om o am ia)
    (show Fits M a a from ⟨am,identity_below W am (fun _ k => k)⟩)
  exact compose_injections W b₀.forcing.carrier_mem p.1 sm c
    (compose_injections W p.1 po.1 sm (power_inj W m.1 am p po k.2) w)

theorem short_head (h : Hyp M D L) (iu : Indexed M U)
    (c : Capacity M n t e) (dn : D ∈ n) (hi : i ∈ D) (he : H ∈ e)
    (all : ∀ j ∈ H, Below M (fiber U A j) e) :
    Below M b₀.forcing.carrier e := by
  have W := b₀.space
  have o := c.upper.rt.1.1
  have a := c.index W
  have q := indexed_part W a o he
  have p := c.join W ((c.top W).sub W a.1 b₀.dom (o.1 _ he)) (c.top W)
  have s := c.short W h dn hi p
  have b := indexed_below W a s.1 s.2
  have k := count b₀ h iu a all b (fun _ m f => short_iff.mpr
    ⟨f.1,m,H,he,o.sub he,graph_size W q m f⟩)
  exact compose_injections W b₀.forcing.carrier_mem s.1 a.1 k s.2
end MixedBV.Ground.Relative.Native.Signed.Fusion.Heads
end
