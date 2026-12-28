import IU1772ResolveBitsProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Shade
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def light (M D V t Γ B₀ O j x y p : ZFSet.{u}) :=
  ∃ C ∈ M, C = current M D V (letters t) j Γ ∧
    ∃ K ∈ M, pair j K ∈ B₀ ∧ ∃ q ∈ C, pair p q ∈ O ∧ RawBit K x y q

section
variable {α : Type (u+1)} {ctx : Env M α} {d v o b g a j x y z p c l h : α → ZFSet.{u}}
variable (W : Space M)
include W

def rawTest (hk : Slot ctx c) (hx : Slot ctx x) (hy : Slot ctx y) (hp : Slot ctx p) :
    Test ctx (fun w => RawBit (c w) (x w) (y w) (p w)) :=
  (Test.eq hx hy).or (((Test.mem hx hy).and (doubleEdge W hx hy hp hk)).or
    ((Test.mem hy hx).and (doubleEdge W hy hx hp hk)))

def lightTest (hd : Slot ctx d) (hv : Slot ctx v) (hl : Slot ctx (fun _ => letters t))
    (hg : Slot ctx g) (hb : Slot ctx b) (ho : Slot ctx o) (hj : Slot ctx j)
    (hx : Slot ctx x) (hy : Slot ctx y) (hp : Slot ctx p) :
    Test ctx (fun w => light M (d w) (v w) t (g w) (b w) (o w) (j w) (x w) (y w) (p w)) :=
  ((currentTest W hd.up hv.up hl.up hj.up hg.up Slot.new).and
    ((Test.edge W hj.up.up Slot.new hb.up.up).and
      (Test.someIn W Slot.new.up ((Test.edge W hp.up.up.up Slot.new ho.up.up.up).and
        (rawTest W Slot.new.up hx.up.up.up hy.up.up.up Slot.new)))).ex).ex
end

variable (W : Space M) (P : InternalForcing M)
    (hn : n ∈ M) (ht : t ∈ M) (hy : Pow M (prod t t) Y)
    (d : Iteration (together W P (firstOrder W hn ht hy)) n t e R B₀ V Γ) (im : i ∈ M)
local notation "Q₁" => Prefix.stage d im
local notation "C₁" => InternalForcing.carrier Q₁
local notation "O₁" => InternalForcing.orderCode Q₁
local notation "F₁" => Quotient.graph M C₁ (InternalForcing.carrier P)
variable (B : GroundZF M) {G : Set P.Conditions} (g₀ : Generic P G)
local notation "F₂" => graph_mem W (InternalForcing.carrier_mem Q₁) (InternalForcing.carrier_mem P)
local notation "S₁" => slice P Q₁ B F₂ g₀
local notation "Fg" => filterSet P G
local notation "Q₀" => firstOrder W hn ht hy
local notation "Np" => extension P G
local notation "A₀" => together W P Q₀
local notation "C₀" => InternalForcing.carrier A₀
local notation "O₀" => InternalForcing.orderCode A₀
local notation "H₀" => host M t C₀
local notation "H₁" => pull M (prod t t) C₁ H₀
local notation "p₀" => pair p (pair a b)
local notation "p₁" => pair p₀ f
variable (se : i ⊆ e) (oi : OrdinalSet i)
local notation "Cs" => InternalForcing.carrier S₁
local notation "Os" => InternalForcing.orderCode S₁
local notation "Rs" => roster d im


variable (ji : j ∈ i) (jk : pair j K ∈ B₀)
local notation "jm" => Space.down W (Iteration.em d) (se ji)
local notation "Qⱼ" => Prefix.stage d jm
local notation "Cⱼ" => InternalForcing.carrier Qⱼ
local notation "Oⱼ" => InternalForcing.orderCode Qⱼ
local notation "Gⱼ" => guest M t Cⱼ K
local notation "D₁" => raw M C₀ n t e
local notation "Hⱼ" => pull M (prod t t) Cⱼ H₀
local notation "pj" => pair p₀ (trim j t f)

include oi jk in
theorem light_iff (m : p₁ ∈ C₁) (xt : x ∈ t) (yt : y ∈ t) :
    light M D₁ V t Γ B₀ O₁ j x y p₁ ↔ Hit Cⱼ Oⱼ Gⱼ (pair x y) pj := by
  have sub := oi.1 _ ji
  have k := restrict_stage d se jm (oi.sub ji) sub m
  constructor
  · rintro ⟨_,_,rfl,L,_,l,q,r,u,w⟩
    rw [(d.schedule.1.2 _ (se ji)).unique l jk] at w
    exact ⟨q,r,horizontal d im se jm sub m k r u,(guest_bit W ht xt yt r).mpr w⟩
  rintro ⟨q,r,u,w⟩
  obtain ⟨v,_,g,_,rfl⟩ := mem_prod.mp (Prefix.bounded d r)
  obtain ⟨l,s⟩ := (stage_order d k r).mp u
  have r' := promote d (im := im) se sub r
  have km := edge_right W d.bm jk
  exact ⟨_,(Qⱼ).carrier_mem,rfl,K,km,jk,_,r,(stage_order d m r').mpr
    ⟨l,fun _ h => (mem_inter.mp (s h)).1⟩,(guest_bit W ht xt yt r).mp w⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Shade
end
