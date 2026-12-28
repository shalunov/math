import IU1772RectanglesRead
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Rectangles
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (b₀ : Bank M D U A R) (hi : i ∈ D) (im : i ∈ M) (s : i ⊆ D)
    (sm : insert i i ∈ M) (inc : insert i i ⊆ D) (P : InternalForcing M)
    {G : Set b₀.forcing.Conditions}
local notation "Q₀" => Bank.left b₀ sm inc
local notation "H₀" => Bank.left b₀ im s
local notation "Gq" => Bank.project b₀ sm inc '' G
local notation "Gh" => Bank.project b₀ im s '' G
local notation "Gp" => MixedBank.projection b₀ hi P j G
variable (B : GroundZF M)
include B in
theorem cofinal_over_site (g : Generic b₀.forcing G) (jm : j ∈ M)
    (l : MixedBank.Projects b₀ hi j P)
    (hn : n ∈ M) (ht : t ∈ M) (ne : Nonvoid t)
    (sz : Below M (prod n (H₀).carrier) n)
    (ym : Y ∈ extension Q₀ Gq) (co : Cofinal n t Y) :
    ∃ w ∈ extension P Gp, Cofinal n t w := by
  have gp := l.2 G g
  have W := generic_space B gp
  have u := ground_subset_extension P (B.basic.checkFragment P) gp
  have xm := b₀.space.prod hn ht
  have am := b₀.space.prod hn (H₀).carrier_mem
  obtain ⟨D,hd,r⟩ := read_over_site b₀ hi im s sm inc P B g jm l xm ym
  obtain ⟨H,hH,f,hit⟩ := selector W hd (u am) (u ht) ne
  refine reindex W (u ht) (u am) (u hn) ne (lift_injection u sz) hH ⟨f,?_⟩
  intro y hy
  obtain ⟨x,hx,z,hz,e,h⟩ := co.2 _ hy
  have eh := pair_mem_prod.mpr ⟨hx,hz⟩
  obtain ⟨p,hp,v⟩ := (r _ eh).mp e
  have ip := pair_mem_prod.mpr (And.intro hx p.property)
  refine ⟨_,ip,z,hz,hit _ ip _ hz
    ⟨⟨x,W.down (u hn) hx,_,W.down (u (H₀).carrier_mem) p.property,_,W.down (u xm) eh,rfl,rfl,v⟩,?_⟩,h⟩
  rintro a ha ⟨b,_,c,_,w,_,eq,rfl,d⟩
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  exact (co.1.2 x hx).unique ((r _ (pair_mem_prod.mpr ⟨hx,ha⟩)).mpr ⟨p,hp,d⟩) e
end MixedBV.Ground.Relative.Native.Signed.Fusion.Rectangles
end
