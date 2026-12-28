import IU1772DecodingQuery
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Decoding
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P : InternalForcing M}
local notation "U₀" => InternalForcing.carrier P
local notation "A₀" => InternalForcing.orderCode P

theorem move_hit {p q : P.Conditions}
    (r : Confined P e X K R) (hx : x ∈ X) (je : j ∈ e) (out : j ∉ R)
    (acts : ∀ s : P.Conditions, Writes j z s.val → Flips.Active j s.val)
    (m : ∀ s : P.Conditions, P.le p s → ¬ Writes j z s.val → P.le q s)
    (u : Hit U₀ A₀ K x p.val) : Hit U₀ A₀ K x q.val := by
  obtain ⟨s,h,l,k⟩ := u
  exact ⟨_,h,m ⟨s,h⟩ l (fun w => out (r x hx ⟨s,h⟩ k j je (acts _ w))),k⟩

theorem answer_stable (r : Confined P e (prod (prod t t) C) K R)
    (v : Confined P e (prod (prod n C) t) L Y)
    (xt : x ∈ t) (je : j ∈ e) (jr : j ∉ R) (jy : j ∉ Y)
    (acts : ∀ z, ∀ s : P.Conditions, Writes j z s.val → Flips.Active j s.val) :
    Insensitive P (answer P C O K L t x c n) n j := by
  intro z zn p q m hit
  obtain ⟨a,ha,l,k⟩ := hit
  obtain ⟨_,_,w,hw,b,i,hi,d,hd,y,hy,u,v',h₁,h₂⟩ := rel_pair.mp k
  have h : ∀ s : P.Conditions, P.le ⟨a,ha⟩ s → ¬ Writes j z s.val → P.le q s :=
    fun s h f => m s (P.trans l h) f
  have i₁ := pair_mem_prod.mpr (And.intro (pair_mem_prod.mpr (And.intro xt hy)) hi)
  have i₂ := pair_mem_prod.mpr (And.intro (pair_mem_prod.mpr (And.intro zn hd)) hy)
  exact ⟨_,q.property,P.refl q,rel_pair.mpr ⟨zn,q.property,w,hw,b,i,hi,d,hd,y,hy,u,v',
    move_hit r i₁ je jr (acts z) h h₁,move_hit v i₂ je jy (acts z) h h₂⟩⟩

theorem answer_seen {G : Set P.Conditions} (gen : Generic P G) (zn : z ∈ n) :
    Flips.Seen P G (answer P C O K L t x c n) z ↔
      ∃ r ∈ C, pair r c ∈ O ∧ ∃ p ∈ C, ∃ q ∈ C, ∃ y ∈ t,
        pair r p ∈ O ∧ pair r q ∈ O ∧ Flips.Seen P G K (pair (pair x y) p) ∧
          Flips.Seen P G L (pair (pair z q) y) := by
  constructor
  · rintro ⟨a,h,k⟩
    obtain ⟨_,_,r,m,l,p,b,q,d,y,u,v,w,x₁,x₂⟩ := rel_pair.mp k
    exact ⟨_,m,l,_,b,_,d,_,u,v,w,(hit_read gen).mp ⟨_,h,x₁⟩,(hit_read gen).mp ⟨_,h,x₂⟩⟩
  rintro ⟨r,m,l,p,b,q,d,y,u,v,w,⟨a,ha,x₁⟩,⟨s,hs,x₂⟩⟩
  obtain ⟨k,h,i,j⟩ := gen.directed ha hs
  exact ⟨_,h,rel_pair.mpr ⟨zn,k.property,_,m,l,_,b,_,d,_,u,v,w,
    ⟨_,a.property,i,x₁⟩,⟨_,s.property,j,x₂⟩⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Decoding
end
