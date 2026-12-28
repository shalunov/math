import IU1772CutSitesSlice
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.CutSites
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack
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
local notation "Ψ" => Placement.enlarged M t (InternalForcing.orderCode A₀) H₀
local notation "D₁" => raw M (InternalForcing.carrier A₀) n t e
local notation "R₀" => trimTable M (InternalForcing.carrier P₀) n t e
local notation "H₁" => Ample M L (InternalForcing.carrier P₀) (prod e t) (bundle A₁)

variable (om : O ∈ M) (o : Digits O) (am : A ∈ M)
variable (ol : O ⊆ L) (lang : ∀ N : ZFSet.{u}, Space N → M ⊆ N → Language N O A)
local notation "φ₀" => StationCode.code (Data.space d₀) om o
local notation "Basis" => Anchored (Data.space d₀) φ₀ L (InternalForcing.carrier P₀)
  (InternalForcing.orderCode P₀) (InternalForcing.carrier A₀) O A n t (bundle A₁)
  (InternalForcing.orderCode A₀) H₀ R₀ e B₀ Ω R
include lbl in
theorem capture_at (h : Hyp M D L) (d : Iteration A₀ n t e R B₀ Ω Γ)
    (je : j ∈ e) (ik : pair j K ∈ B₀)
    {G : Set (P₀).Conditions} (g : Generic P₀ G)
    (T₁ H χ : ZFSet.{u}) :
    let Q := Prefix.stage d (d₀.space.down d.em je)
    let m := graph_mem d₀.space Q.carrier_mem (P₀).carrier_mem
    let S₁ := slice P₀ Q B m g
    let U := sectionH (extension P₀ G) χ
    Chain M (extension P₀ G) n t U T₁ j H ((filterSet P₀ G :: Ψ j K Q.carrier A₁) ++ [T₁]) →
    ChainCondition S₁ t → ∀ v ∈ t, ∀ z ∈ t, TraceAt (extension P₀ G) t H v z →
      ∀ x ∈ z, ∀ y ∈ z, ∃ c ∈ z,
        CoversAt Q.carrier Q.orderCode (guest M t Q.carrier K) (filterSet P₀ G) x y c := by
  intro Q m S₁ U ch cc v vt z zt tr x xz y yz
  obtain ⟨a,_,av,face⟩ := tr
  obtain ⟨elem,params,_⟩ := ch.2.2.2.2.2 _ vt _ av
  have fm : filterSet P₀ G ∈ a := params _ (List.mem_append.mpr (.inl (.head _)))
  have cm : Q.carrier ∈ a := params _ (List.mem_append.mpr (.inl (.tail _ (.tail _ (.tail _ (.head _))))))
  have om : Q.orderCode ∈ a := params _ (List.mem_append.mpr (.inl (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have rm : guest M t Q.carrier K ∈ a := params _ (List.mem_append.mpr (.inl (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  have tm : t ∈ a := params _ (List.mem_append.mpr (.inl (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
  have ot := d₀.ordinal.sub lbl.2.1
  exact reflect_bound (section_transitive (generic_space B g)) elem face tm cm om rm fm
    xz yz ot zt ((at_prefix d₀ hi lbl B hn ht hy h d je ik g).2 cc x
      (ot.1 _ zt _ xz) y (ot.1 _ zt _ yz))
end MixedBV.Ground.Relative.Native.Signed.Fusion.CutSites
end
