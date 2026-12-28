import IU1772AccumulationPair
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Accumulation
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


theorem conflict (d : Challenges N r O C F H A) :
    ¬∃ f ∈ N, SameDegree N (arena r C F) (ties r C F A) r H f := by
  rintro ⟨f,fm,s⟩
  obtain ⟨c,hc,b,_,k,w⟩ := inside d s
  obtain ⟨D,q⟩ := d.guests _ hc
  have l := d.lost c b D k q
  obtain ⟨g,gm,inj,t⟩ := coupled d fm s k w
  refine lost_read d.space l ⟨_,gm,inj,?_⟩
  intro i hi j hj p hp z hz u v
  obtain ⟨x,y,rfl,a,m⟩ := t _ _ u
  obtain ⟨x',y',rfl,a',m'⟩ := t _ _ v
  have ex := chip_read d s k q hi hj a m'
  have ey := chip_read d s k q hj hi a' m
  constructor
  · intro e
    refine decode_pair.mpr ⟨pair_mem_prod.mp hp,pair_mem_prod.mp hz,?_,ex.mp e,
      ey.mp (((l.1.2 _ hi).2 _ hj).mp e)⟩
    intro eq
    have ij := inj.2 _ _ _ (eq ▸ u) v
    exact (l.1.2 _ hi).1 (ij.symm ▸ e)
  exact fun e => ex.mpr (decode_pair.mp e).2.2.2.1

theorem accumulated (d : LimitBase N r O) (sq : Squares N r) (bad : Balls.BadCofinal N r)
    (sm : s ∈ N) (rs : Next N r s) (power : PowerSize N r s) :
    Minimum N .bipartite r s ∧ Minimum N .valency r s := by
  obtain ⟨C,F,v⟩ := levels d sq bad
  have a : Hard N .bipartite r := by
    intro H hm _
    obtain ⟨A,u⟩ := challenges v hm
    exact ⟨_,arena_mem u,_,ties_mem u,challenge_guest u,conflict u⟩
  have b : Hard N .valency r := by
    intro H hm h
    obtain ⟨X,xm,D,dm,s,k⟩ := a H hm h
    obtain ⟨u,⟨f,fm,i,_⟩,m,_⟩ := (show BipGuest N r X D from s)
    exact ⟨_,xm,_,dm,show LowGraph N r X D from ⟨⟨u,_,fm,i⟩,m⟩,k⟩
  exact ⟨(maximum_iff d sm rs power _).mpr (family_escape d _ (.inl rfl) a),
    (maximum_iff d sm rs power _).mpr (family_escape d _ (.inr (.inl rfl)) b)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Accumulation
end
