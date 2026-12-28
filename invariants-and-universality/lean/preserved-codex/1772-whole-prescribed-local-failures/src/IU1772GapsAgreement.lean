import IU1772GapsGroups
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (b₀ : Bank M D U A R) (hi : i ∈ D) (hm : H ∈ M) (hs : H ⊆ D)
local notation "P₀" => Bank.forcing b₀
local notation "Q₀" => Bank.left b₀ hm hs
local notation "h₀" => Bank.project b₀ hm hs

theorem same_head (last : ∀ j ∈ D, j ≠ i → j ∈ H)
    (p q : (P₀).Conditions) (e : (h₀ p).val = (h₀ q).val)
    (z : Joint (b₀.site hi) (b₀.read hi p).val (b₀.read hi q).val) :
    Joint P₀ p.val q.val := by
  obtain ⟨u,m,a,b⟩ := z
  let r : (b₀.site hi).Conditions := ⟨u,m⟩
  let v := b₀.update hi p r
  refine ⟨_,v.property,(b₀.update_complete hi p r a).1,?_⟩
  apply rel_pair.mpr
  refine ⟨v.property,q.property,?_⟩
  have k := graph_iff.mp q.property
  intro j l x hx y hy w t
  by_cases ji : j = i
  · subst j
    rw [put_here.mp w,(k.2.1.2 _ hi).unique t (b₀.read_edge hi q)]
    exact (b₀.site_le hi).mp (show (b₀.site hi).le r _ from b)
  have s : pair j x ∈ (h₀ p).val :=
    part_pair.mpr ⟨(put_away l ji hx).mp w,last _ l ji,hx⟩
  rw [e] at s
  exact b₀.reflexive k _ l _ hx _ hy (part_pair.mp s).1 t

theorem encoded_head (em : e ∈ M) (v : El e → (P₀).Conditions)
    (ev : Encoded M (fun k => (v k).val)) :
    Encoded M (fun k => (h₀ (v k)).val) := by
  have W := b₀.space
  obtain ⟨F,fm,r⟩ := ev
  obtain ⟨m,_,q⟩ := b₀.project_code hm hs
  let Z := pairSep (fun p y => y = part H U p) (P₀).carrier (Q₀).carrier
  let K := pairSep (fun i y => ∃ p ∈ M, pair i p ∈ F ∧ pair p y ∈ Z) e (Q₀).carrier
  have a := two fm m
  have k : K ∈ M := relation W em (Q₀).carrier_mem a _
    (((Test.edge W Slot.new.up.up Slot.new (parameter a 0).up.up.up).and
      (Test.edge W Slot.new Slot.new.up (parameter a 1).up.up.up)).ex)
  refine ⟨K,k,?_⟩
  intro i y
  rw [rel_pair]
  constructor
  · rintro ⟨_,_,p,_,u,w⟩
    rw [(r i p).mp u] at w
    exact (q (v i) y).mp w
  rintro rfl
  exact ⟨i.property,(h₀ (v i)).property,_,W.down (P₀).carrier_mem (v i).property,
    (r i _).mpr rfl,(q (v i) _).mpr rfl⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
end
