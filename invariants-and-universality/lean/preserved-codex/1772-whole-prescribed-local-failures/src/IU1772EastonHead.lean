import IU1772EastonTail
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
theorem head_meets {G : Set (P₀).Conditions} (g : Generic P₀ G)
    (im : i ∈ M) (ym : Y ∈ M) (fm : F ∈ M) (q : (T₀).Conditions)
    (d : ∀ p : (Q₀).Conditions, ∃ r : (Q₀).Conditions,
      (Q₀).le r p ∧ Picks C₀ O₀ F Y i (unite b₀ hm hs r q).val) :
    ∃ p ∈ h₀ '' G, Picks C₀ O₀ F Y i (unite b₀ hm hs p q).val := by
  have W := b₀.space
  have v := ((((two (P₀).carrier_mem (P₀).order_mem).cons fm).cons ym).cons im).cons
    (W.down (T₀).carrier_mem q.property)
  obtain ⟨Z,m,k⟩ := select W (Q₀).carrier_mem v (jointTest W
    (parameter v 4) (parameter v 5) (parameter v 3) (parameter v 2)
    (parameter v 1) input (parameter v 0))
  have den (p : (Q₀).Conditions) : ∃ r, (Q₀).le r p ∧ r.val ∈ Z := by
    obtain ⟨r,u,a⟩ := d p
    exact ⟨r,u,(k _).mpr ⟨r.property,a⟩⟩
  obtain ⟨p,u,a⟩ := (b₀.project_generic hm hs g).meets m (fun _ e => ((k _).mp e).1) den
  exact ⟨p,u,((k _).mp a).2⟩

def reduced (X F q : ZFSet.{u}) :=
  pairSep (fun x p => Hit C₀ O₀ F x (p ∪ q)) X Q₁

theorem reduced_mem (xm : X ∈ M) (fm : F ∈ M) (q : (T₀).Conditions) :
    reduced b₀ hm hs X F q.val ∈ M := by
  have W := b₀.space
  have v := ((two (P₀).carrier_mem (P₀).order_mem).cons fm).cons (W.down (T₀).carrier_mem q.property)
  apply relation W xm (Q₀).carrier_mem v
  apply ((unionTest W Slot.new Slot.new.up (parameter v 0).up.up.up).and
    (hitTest W (parameter v 2).up.up.up (parameter v 3).up.up.up (parameter v 1).up.up.up
      Slot.new.up.up Slot.new)).ex.iff_of
  intro w e
  exact ⟨fun ⟨p,_,a,l⟩ => by dsimp only at a l; subst p; exact l,
    fun r => ⟨_,W.union (Slot.new.inside e) (W.down (T₀).carrier_mem q.property),rfl,r⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Easton
end
