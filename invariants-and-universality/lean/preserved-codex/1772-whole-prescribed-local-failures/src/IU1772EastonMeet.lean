import IU1772EastonShort
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Easton
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {P : InternalForcing M}
theorem generic_meet (W : Space M) (nm : n ∈ M) (on' : OrdinalSet n)
    (idx : Indexed M P.carrier) (cl : ClosedAt P n)
    (xm : X ∈ M) (sm : SmallIn M n X) (rm : R ∈ M) (ds : DenseList P X R)
    {G : Set P.Conditions} (g : Generic P G) :
    ∃ q ∈ G, ∀ x ∈ X, ∃ z : P.Conditions, pair x z.val ∈ R ∧ P.le q z := by
  have v := ((two P.carrier_mem P.order_mem).cons rm).cons xm
  obtain ⟨C,m,k⟩ := select W P.carrier_mem v (Test.every W (parameter v 0)
    (Test.someIn W (parameter v 2).up ((Test.edge W Slot.new.up Slot.new (parameter v 1).up.up).and
      (Test.edge W input.up.up Slot.new (parameter v 3).up.up))))
  have d (p : P.Conditions) : ∃ q, P.le q p ∧ q.val ∈ C := by
    obtain ⟨q,t,c⟩ := meet_small W nm on' idx cl xm sm rm ds p
    refine ⟨q,t,(k _).mpr ⟨q.property,?_⟩⟩
    intro x u
    obtain ⟨z,r,l⟩ := c _ u
    exact ⟨_,z.property,r,l⟩
  obtain ⟨q,u,e⟩ := g.meets m (fun _ r => ((k _).mp r).1) d
  refine ⟨q,u,?_⟩
  intro x l
  obtain ⟨p,y,a,b⟩ := ((k _).mp e).2 _ l
  exact ⟨⟨p,y⟩,a,b⟩

theorem decide (p : P.Conditions) (F Y i : ZFSet.{u}) :
    ∃ q, P.le q p ∧ Picks P.carrier P.orderCode F Y i q.val := by
  by_cases b : ∃ q : P.Conditions, P.le q p ∧ ∃ y ∈ Y, Hit P.carrier P.orderCode F (pair i y) q.val
  · obtain ⟨q,l,w⟩ := b
    exact ⟨q,l,.inl w⟩
  exact ⟨p,P.refl p,.inr fun y m q u k h => b ⟨⟨_,u⟩,k,y,m,h⟩⟩

theorem decision_mono {p q : P.Conditions} (l : P.le p q)
    (k : Picks P.carrier P.orderCode F Y i q.val) :
    Picks P.carrier P.orderCode F Y i p.val := by
  rcases k with ⟨y,m,v⟩|k
  · exact .inl ⟨y,m,hit_mono l v⟩
  exact .inr fun _ a => no_mono l (k _ a)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Easton
end
