import IU1772TuplesVary
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Tuples
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem tuple_inj (W : Space M) (V : Space Z) (sub : M ⊆ Z) (ns : NoShort M Z n)
    (idx : Indexed M n) (on' : OrdinalSet n) (cm : C ∈ M) (sm : SmallIn M n C)
    (ne : ∃ p, p ∈ C) (tm : t ∈ M) (seq : Sequences M C t X)
    (fm : F ∈ Z) (fn : Injects (prod C t) t F) :
    Injects t X (tupleMap t C X F) := by
  refine ⟨⟨rel_sub,?_⟩,?_⟩
  · intro x hx
    have u := line_fn fn.1 hx
    have l := line_mem V (sub cm) (sub tm) fm (sub (W.down tm hx))
    have b := tuple_old W V sub ns idx on' cm sm tm l u
    refine ⟨_,rel_pair.mpr ⟨hx,(seq.2 _).mpr ⟨b,u⟩,fun _ _ _ _ k => (rel_pair.mp k).2.2⟩,?_⟩
    intro a k
    obtain ⟨_,ha,r⟩ := rel_pair.mp k
    have g := ((seq.2 _).mp ha).2
    apply ZFSet.ext
    intro y
    constructor
    · intro w
      obtain ⟨p,hp,z,hz,rfl⟩ := mem_prod.mp (g.1 w)
      exact rel_pair.mpr ⟨hp,hz,r _ hp _ hz w⟩
    intro w
    obtain ⟨p,hp,z,hz,rfl⟩ := mem_prod.mp (u.1 w)
    obtain ⟨j,v,_⟩ := g.2 p hp
    rw [single_value fn.1 (rel_pair.mp w).2.2 (r p hp j (pair_mem_prod.mp (g.1 v)).2 v)]
    exact v
  intro x y a k l
  obtain ⟨p,hp⟩ := ne
  obtain ⟨_,ha,r⟩ := rel_pair.mp k
  have g := ((seq.2 _).mp ha).2
  obtain ⟨j,v,_⟩ := g.2 p hp
  have jt := (pair_mem_prod.mp (g.1 v)).2
  exact (pair_inj.mp (fn.2 _ _ _ (r _ hp _ jt v) ((rel_pair.mp l).2.2 _ hp _ jt v))).2

theorem tuple_induced (seq : Sequences M C t X)
    (s : Simple t D) (sub : A ⊆ C)
    (r : ∀ x ∈ t, ∀ y ∈ t, pair x y ∈ D ↔ ∃ p ∈ A, pair (pair x y) p ∈ L)
    (fn : Relative.Induced Z (prod C t) (copies C t L) t H F)
    (inj : Injects t X (tupleMap t C X F)) :
    Relative.Induced N t D X (host X A t H) (tupleMap t C X F) := by
  refine ⟨inj,?_⟩
  intro x hx y hy a ha b hb k l
  have fa := ((seq.2 _).mp ha).2
  have fb := ((seq.2 _).mp hb).2
  have lift (p) (hp : p ∈ C) (i) (hi : i ∈ t) (j) (hj : j ∈ t)
      (u : pair p i ∈ a) (v : pair p j ∈ b) :=
    fn.2 _ (pair_mem_prod.mpr ⟨hp,hx⟩) _ (pair_mem_prod.mpr ⟨hp,hy⟩) _ hi _ hj
      ((rel_pair.mp k).2.2 _ hp _ hi u) ((rel_pair.mp l).2.2 _ hp _ hj v)
  constructor
  · intro d
    obtain ⟨p,m,w⟩ := (r x hx y hy).mp d
    have hp := sub m
    obtain ⟨i,u,_⟩ := fa.2 p hp
    obtain ⟨j,v,_⟩ := fb.2 p hp
    have hi := (pair_mem_prod.mp (fa.1 u)).2
    have hj := (pair_mem_prod.mp (fb.1 v)).2
    have ne : x ≠ y := fun e => (s.2 _ hy).1 (e ▸ d)
    exact rel_pair.mpr ⟨ha,hb,p,m,i,hi,j,hj,u,v,(lift p hp i hi j hj u v).mp
      (copies_pair.mpr ⟨⟨hp,hx⟩,⟨hp,hy⟩,rfl,ne,.inl w⟩)⟩
  intro d
  obtain ⟨_,_,p,m,i,hi,j,hj,u,v,h⟩ := rel_pair.mp d
  rcases (copies_pair.mp ((lift p (sub m) i hi j hj u v).mpr h)).2.2.2.2 with a|b
  · exact (r _ hx _ hy).mpr ⟨p,m,a⟩
  exact ((s.2 _ hx).2 _ hy).mpr ((r _ hy _ hx).mpr ⟨p,m,b⟩)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tuples
end
