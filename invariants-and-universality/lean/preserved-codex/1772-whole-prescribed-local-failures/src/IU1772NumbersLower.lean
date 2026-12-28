import IU1772NumbersSeparate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Numbers
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀

local notation "A₁" => fixed (e := e) d₀ hi hn ht hy ∅
local notation "H₀" => host M t (InternalForcing.carrier A₀)
local notation "Ψ" => enlarged M t (InternalForcing.orderCode A₀) H₀
local notation "D₁" => raw M (InternalForcing.carrier A₀) n t e
include lbl B in
theorem lower (H : Hyp M D L) (c : Capacity M n t e)
    {G : Set (P₀).Conditions} (g : Generic P₀ G)
    (W : Space N) (sub : M ⊆ N) (gs : filterSet P₀ G ∈ N)
    (rn : Initial N n) (pc : Pow N (prod n n) Z) (iz : Indexed N Z) :
    Below N e Z := by
  have V₀ := d₀.space
  have nm := c.lower.idx.1
  have tm := c.lower.tm
  have em := c.upper.tm
  obtain ⟨R,rm,u,lk,b⟩ := prepared_long d₀ hi lbl B H g
  have r := transfer B g W sub gs (V₀.prod em tm) rm u
  obtain ⟨X₁,a,f,fm,i₁⟩ := baseline V₀ H c.lower (d₀.true_labels hi lbl).2.2.1
  let L₁ := pairSep (RowCode N n t R X₁ f) e Z
  have v := (((two (sub nm) (sub tm)).cons r).cons (sub a.1)).cons (sub fm)
  have l : L₁ ∈ N := relation W (sub em) pc.1 v _
    (codeTest W (parameter v 3).up.up (parameter v 4).up.up (parameter v 2).up.up
      (parameter v 1).up.up (parameter v 0).up.up Slot.new.up Slot.new)
  refine thin_relation W (sub em) iz l ?_ ?_
  · intro j je
    obtain ⟨q,qm,w⟩ := b j je
    have s : q ⊆ prod n t := by
      intro z k
      obtain ⟨x,h,y,m,rfl⟩ := mem_prod.mp (w.1.1 k)
      exact pair_mem_prod.mpr ⟨h,(payload_iff.mp m).1⟩
    have qn := transfer B g W sub gs (V₀.prod nm tm) qm s
    obtain ⟨y,yz,cy⟩ := make_code W (sub nm) (sub tm) (sub a.1) (sub fm) i₁ pc ⟨q,qn,w⟩
    exact ⟨_,yz,rel_pair.mpr ⟨je,yz,cy⟩⟩
  intro j k z p q
  obtain ⟨hj,_,w⟩ := rel_pair.mp p
  obtain ⟨hk,_,t₁⟩ := rel_pair.mp q
  exact code_unique W (sub nm) rn sub lk a i₁ hj hk w t₁
end MixedBV.Ground.Relative.Native.Signed.Fusion.Numbers
end
