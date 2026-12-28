import IU1772PlanMarksOverlap
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.PlanMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact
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
include lbl am ol lang in
theorem actual_allocation (h : Hyp M D L) (z : CollectionZF M)
    (d : Iteration A₀ n t e R B₀ Ω Γ) (b : Basis)
    {G : Set (P₀).Conditions} (g : Generic P₀ G)
    (im : I ∈ M) (s : I ⊆ e) (oi : OrdinalSet I) :
    let Q := Prefix.stage d im
    let m := graph_mem d₀.space Q.carrier_mem (P₀).carrier_mem
    let S₁ := slice P₀ Q B m g
    ∃ Z : Code P₀, ReadsTable P₀ R₀ Z ∧ TrimRead P₀ G n t e (Z.get G) ∧
      LockedIntersections M n t e (Z.get G) ∧
      Allocation M (extension P₀ G) S₁.carrier n t I (Z.get G) := by
  intro Q m S₁
  have W := d₀.space
  obtain ⟨χ,_,_,_,Z,rd,v⟩ := actual_stations d₀ hi lbl B hn ht hy om o am ol lang h z d b
  have tr : TrimRead P₀ G n t e (Z.get G) := by
    have et := (d₀.true_labels hi lbl).2.2.2.1
    obtain ⟨K,k,_⟩ := d.schedule.1.2 t et
    obtain ⟨_,_,u⟩ := v t et K k
    exact (u G g).2.1
  refine ⟨Z,rd,tr,old_intersections d₀ hi lbl g tr,?_⟩
  intro j ji
  obtain ⟨K,k,_⟩ := d.schedule.1.2 j (s ji)
  obtain ⟨N,eq,q⟩ := v j (s ji) K k
  have ch := (q G g).2.2.2
  refine ⟨N.get G,N.mem G,⟨_,ch.1⟩,ch.2.2.2.2.1,?_⟩
  rintro x xt y yt ⟨r,rm,u⟩
  obtain ⟨a,f,rfl,mark⟩ := u
  obtain ⟨k₀,l⟩ := (is_live W P₀ Q₀ d im B g _).mp rm
  have a₁ := read_mark W P₀ Q₀ d im B g ht N s oi ji k eq k₀ l xt yt mark
  refine ⟨a₁,?_⟩
  obtain ⟨_,r,rt,⟨_,_,step,_⟩,trace⟩ := a₁
  have tr₁ := trace
  obtain ⟨u,_,p,_⟩ := tr₁
  obtain ⟨_,_,_,w,wt,_,iff,v⟩ := ch.2.2.2.2.2 r rt _ p
  rw [(iff y yt).mp trace]
  exact (v (Spines.nonlimit step)).2.2.1
end MixedBV.Ground.Relative.Native.Signed.Fusion.PlanMarks
end
