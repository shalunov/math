import IU1772WiresRefine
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
def ready (M C A T : ZFSet.{u}) :=
  ZFSet.sep (fun p => split M p fun _ f => Settled C A T f p) C

theorem ready_mem (W : Space M) (Q : InternalForcing M) (tm : T ∈ M) :
    ready M Q.carrier Q.orderCode T ∈ M := by
  have v := (two Q.carrier_mem Q.order_mem).cons tm
  exact sep_mem W Q.carrier_mem v _
    (splitTest W input (fun w _ f => Settled Q.carrier Q.orderCode T f w)
      (settledTest W (parameter v 1).up.up (parameter v 2).up.up
        (parameter v 0).up.up Slot.new input.up.up))

theorem saturate (h : Hyp M D L) (sc : Scale M D L X) (dn : D ∈ n) (jd : j ∈ D)
    (s : i ⊆ e) (o : OrdinalSet i) (idx : Indexed M C₁) (hn : Indexed M n)
    (closed : ClosedAt Q₁ n) (p : (Q₁).Conditions) :
    ∃ q, (Q₁).le q p ∧ q.val ∈ ready M C₁ O₁ T₁ := by
  have W := d.space
  have tm := ticket_code d im
  obtain ⟨v,enc,le,adv⟩ := run_seq W d.nm d.reg.1.1 idx closed dn
    (progress_mem W Q₁ tm) (all_before d im h idx hn closed tm) p
  have cmp (i j : El D) : (Q₁).le (v i) (v j) ∨ (Q₁).le (v j) (v i) := by
    rcases h.cf.1.2.2 _ i.property _ j.property with k|k|k
    · exact .inr (adv i j k).1
    · rw [show i = j from Subtype.ext k]
      exact .inl ((Q₁).refl _)
    exact .inl (adv j i k).1
  obtain ⟨q,l⟩ := closed D dn v enc cmp
  obtain ⟨a,f,m,b,k⟩ := support_union d im s o h (limit_scale h sc) jd v enc adv q l
  obtain ⟨am,fm⟩ := pair_mem_prod.mp (Prefix.bounded d m)
  exact ⟨⟨_,m⟩,(Q₁).trans b (le ⟨j,jd⟩),mem_sep.mpr ⟨m,split_iff.mpr
    ⟨W.down P.carrier_mem am,W.down (short_ground d) fm,k⟩⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
end
