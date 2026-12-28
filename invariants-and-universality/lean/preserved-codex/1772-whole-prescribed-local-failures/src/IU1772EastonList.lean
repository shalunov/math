import IU1772EastonJoin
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
section
variable {B : Type (u+1)} {ctx : Env M B} {X₁ X₂ X₃ X₄ X₅ X₆ X₇ : B → ZFSet.{u}}
variable (W : Space M)
include W in
def jointTest (hc : Slot ctx X₁) (ho : Slot ctx X₂) (hf : Slot ctx X₃)
    (hy : Slot ctx X₄) (hi : Slot ctx X₅) (hp : Slot ctx X₆) (hq : Slot ctx X₇) :
    Test ctx (fun v => Picks (X₁ v) (X₂ v) (X₃ v) (X₄ v) (X₅ v) (X₆ v ∪ X₇ v)) := by
  apply ((unionTest W Slot.new hp.up hq.up).and
    (pickTest W hc.up ho.up hf.up hy.up hi.up Slot.new)).ex.iff_of
  intro v h
  exact ⟨fun ⟨p,_,e,l⟩ => by dsimp only at e l; subst p; exact l,
    fun r => ⟨_,W.union (hp.inside h) (hq.inside h),rfl,r⟩⟩
end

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
def requests (I Y F : ZFSet.{u}) :=
  pairSep (fun a q => split M a fun i p =>
    ∃ r ∈ Q₁, pair r p ∈ Q₂ ∧ Picks C₀ O₀ F Y i (r ∪ q)) (prod I Q₁) T₁

theorem requests_mem (im : I ∈ M) (ym : Y ∈ M) (fm : F ∈ M) :
    requests b₀ hm hs I Y F ∈ M := by
  have W := b₀.space
  have v := ((((two (P₀).carrier_mem (P₀).order_mem).cons fm).cons ym).cons
    (Q₀).order_mem).cons (Q₀).carrier_mem
  exact relation W (W.prod im (Q₀).carrier_mem) (T₀).carrier_mem v _
    (splitTest W Slot.new.up (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) i p =>
      ∃ r ∈ Q₁, pair r p ∈ Q₂ ∧ Picks C₀ O₀ F Y i (r ∪ w.1))
      (Test.someIn W (parameter v 0).up.up.up.up
        ((Test.edge W Slot.new Slot.new.up (parameter v 1).up.up.up.up.up).and
          (jointTest W (parameter v 4).up.up.up.up.up (parameter v 5).up.up.up.up.up
            (parameter v 3).up.up.up.up.up (parameter v 2).up.up.up.up.up Slot.new.up.up
            Slot.new Slot.new.up.up.up))))

theorem requests_read (im : I ∈ M) (hi : i ∈ I) (p : (Q₀).Conditions) (q : (T₀).Conditions) :
    pair (pair i p.val) q.val ∈ requests b₀ hm hs I Y F ↔
      ∃ r : (Q₀).Conditions, (Q₀).le r p ∧ Picks C₀ O₀ F Y i (unite b₀ hm hs r q).val := by
  unfold requests
  rw [rel_pair,split_iff]
  exact ⟨fun ⟨_,_,_,_,r,u,v,k⟩ => ⟨⟨r,u⟩,v,k⟩,fun ⟨r,u,w⟩ =>
    ⟨pair_mem_prod.mpr ⟨hi,p.property⟩,q.property,b₀.space.down im hi,
      b₀.space.down (Q₀).carrier_mem p.property,_,r.property,u,w⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Easton
end
