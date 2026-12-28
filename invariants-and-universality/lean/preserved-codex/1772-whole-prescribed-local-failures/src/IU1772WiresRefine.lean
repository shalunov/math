import IU1772WiresStep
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
theorem support_union (s : i ⊆ e) (o : OrdinalSet i) (h : Hyp M D L) (high : High D D)
    (hd : j ∈ D) (v : El D → (Q₁).Conditions) (enc : Encoded M (fun i => (v i).val))
    (adv : ∀ i j : El D, i.val ∈ j.val → (Q₁).le (v j) (v i) ∧
      pair (v i).val (v j).val ∈ progress M C₁ O₁ T)
    (q : (Q₁).Conditions) (l : ∀ i, (Q₁).le q (v i)) :
    ∃ a f, pair a f ∈ C₁ ∧ pair (pair a f) (v ⟨j,hd⟩).val ∈ O₁ ∧ Settled C₁ O₁ T f (pair a f) := by
  have W := d.space
  choose b hb g hg eq using fun k => mem_prod.mp (Prefix.bounded d (v k).property)
  have m (k) : pair (b k) (g k) ∈ C₁ := (eq k) ▸ (v k).property
  have ef : Encoded M (fun k => pair (b k) (g k)) := (funext eq) ▸ enc
  have eg := (unpack W h.index P.carrier_mem (short_ground d) hb hg ef).2
  obtain ⟨f,fm,u⟩ := Encoded.merge W h.index (W.prod d.em (letters_mem W d.tm))
    eg (fun k => (short_iff.mp (hg k)).1)
  obtain ⟨a,am,r,rm,eq₀⟩ := mem_prod.mp (Prefix.bounded d q.property)
  have qm : pair a r ∈ C₁ := eq₀ ▸ q.property
  have st (k) : pair a (b k) ∈ P.orderCode ∧ g k ⊆ r := by
    have le := l k
    change pair q.val (v k).val ∈ O₁ at le
    rw [eq₀,eq k] at le
    exact (stage_order d qm (m k)).mp le
  have sub : f ⊆ r := by
    intro x y
    obtain ⟨k,c⟩ := (u x).mp y
    exact (st k).2 c
  have inc (k) : g k ⊆ f := fun _ y => (u _).mpr ⟨k,y⟩
  have step {k l : El D} (lt : k.val ∈ l.val) : g k ⊆ g l := by
    have le := (adv k l lt).1
    change pair (v l).val (v k).val ∈ O₁ at le
    rw [eq k,eq l] at le
    exact ((stage_order d (m l) (m k)).mp le).2
  have both {x y : ZFSet.{u}} (xf : x ∈ f) (yf : y ∈ f) :
      ∃ k, x ∈ g k ∧ y ∈ g k := by
    obtain ⟨k,b⟩ := (u x).mp xf
    obtain ⟨l,c⟩ := (u y).mp yf
    obtain ⟨i,m,r,s⟩ := join_cut h.cf.1 high k.property l.property
    exact ⟨⟨i,m⟩,step r b,step s c⟩
  have af : pair a f ∈ C₁ := by
    have z := short_iff.mp rm
    refine assemble d s o am (short_iff.mpr ⟨fun _ y => z.1 (sub y),fm,
      small_sub W d.nm z.2.2 fm sub⟩) (fun _ y => ((stage_iff d im s).mp qm).2.2.1 (sub y)) ?_
    intro j _ x _ hx y _ hy
    obtain ⟨k,b,c⟩ := both hx hy
    exact ⟨_,_,m k,(st k).1,inc k,b,c⟩
  let r' : (Q₁).Conditions := ⟨_,af⟩
  have below (k) : (Q₁).le r' (v k) := by
    change pair (pair a f) (v k).val ∈ O₁
    rw [eq k]
    exact (stage_order d af (m k)).mpr ⟨(st k).1,inc k⟩
  refine ⟨_,_,af,below ⟨j,hd⟩,?_⟩
  intro x xf y yf
  obtain ⟨k,hx,hy⟩ := both xf yf
  obtain ⟨l,ld,kl⟩ := high _ k.property
  have ok := (rel_pair.mp (adv k ⟨l,ld⟩ kl).2).2.2
  rw [eq k] at ok
  exact decided_mono (below ⟨l,ld⟩) ((split_iff.mp ok).2.2 _ hx _ hy)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
end
