import IU1772WiresAdvance
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {P : InternalForcing M} (d : Iteration P n t e R B₀ V Γ) (im : i ∈ M)
local notation "Q₁" => Prefix.stage d im
local notation "C₁" => InternalForcing.carrier Q₁
local notation "O₁" => InternalForcing.orderCode Q₁
local notation "E₁" => entries e t
local notation "D₁" => raw M (InternalForcing.carrier P) n t e
local notation "T₁" => tickets M D₁ V t (InternalForcing.orderCode P) B₀ Γ O₁ E₁ C₁

theorem all_before (h : Hyp M D L) (idx : Indexed M C₁) (hn : Indexed M n)
    (closed : ClosedAt Q₁ n) (tm : T ∈ M) (p : (Q₁).Conditions) :
    ∃ q, (Q₁).le q p ∧ ∀ r, (Q₁).le p r → pair r.val q.val ∈ progress M C₁ O₁ T := by
  have W := d.space
  obtain ⟨a,ma,f,mf,eq⟩ := mem_prod.mp (Prefix.bounded d p.property)
  obtain ⟨_,fm,s⟩ := short_iff.mp mf
  obtain ⟨q,qp,e⟩ := decide_short W d.nm d.reg.1.1 idx closed tm (W.prod fm fm)
    (small_pairs W h hn d.reg fm s) p
  refine ⟨q,qp,?_⟩
  intro r l
  obtain ⟨b,mb,g,mg,er⟩ := mem_prod.mp (Prefix.bounded d r.property)
  have pm := p.property
  have rm := r.property
  change pair p.val r.val ∈ O₁ at l
  rw [eq] at pm l
  rw [er] at rm l
  have sub := ((stage_order d pm rm).mp l).2
  exact rel_pair.mpr ⟨r.property,q.property,er.symm ▸
    (show split M (pair b g) (fun _ l => Settled C₁ O₁ T l q.val) from split_iff.mpr
      ⟨W.down P.carrier_mem mb,W.down (short_ground d) mg,
        fun _ k _ v => e _ (pair_mem_prod.mpr ⟨sub k,sub v⟩)⟩)⟩

theorem ticket_code : T₁ ∈ M := by
  have W := d.space
  exact tickets_mem W (W.prod P.carrier_mem (short_ground d)) d.power.1 d.tm P.order_mem
    d.bm d.code (Q₁).order_mem (W.prod d.em (letters_mem W d.tm)) (Q₁).carrier_mem
end MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
end
