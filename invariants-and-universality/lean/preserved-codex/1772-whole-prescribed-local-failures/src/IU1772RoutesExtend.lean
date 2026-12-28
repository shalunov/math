import IU1772RoutesStart
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Routes
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


theorem follow (W : Space N) (xm : X ∈ N) (oj : OrdinalSet j) (h : Relative.Walk N X D i x y)
    (t : Step i j) (hz : z ∈ X) (k : y = z ∨ pair y z ∈ D) :
    Relative.Walk N X D j x z := by
  obtain ⟨l,lm,f,fm,s,fn,⟨o,ol,m,e⟩,p,a⟩ := h
  have eq := (step_one s).trans (step_one t).symm
  subst l
  have nf := append_func fn hz
  have add {r w} (rj : r ∈ j) (u : pair r w ∈ insert (pair j z) f) : pair r w ∈ f := by
    refine (mem_insert_iff.mp u).resolve_left ?_
    intro l
    have b : j ∈ j := (pair_inj.mp l).1 ▸ rj
    exact mem_asymm b b
  refine ⟨_,insert_mem W lm lm,_,insert_mem W (W.pairing lm (W.down xm hz)) fm,
    ⟨mem_insert _ _,fun _ v => mem_insert_of_mem _ v,fun _ v => (mem_insert_iff.mp v).symm⟩,nf,
    ⟨_,mem_insert_of_mem _ ol,m,mem_insert_of_mem _ e⟩,mem_insert _ _,?_⟩
  intro b _ c cj bc u ux v vx r q
  rcases mem_insert_iff.mp cj with rfl|cj
  · have h := prev_unique bc t
    have l := (fn.2 b bc.1).unique (add bc.1 r) (h.symm ▸ p)
    have w := (nf.2 _ (mem_insert _ _)).unique q (mem_insert _ _)
    rw [l,w]
    exact k
  have bj := oj.1 _ cj _ bc.1
  exact a _ bj _ cj bc _ ux _ vx (add bj r) (add cj q)

theorem peel (W : Space N) (xm : X ∈ N) {n : Nat}
    (h : Relative.Walk N X D (num (n+1)) x y) :
    ∃ z ∈ X, Relative.Walk N X D (num n) x z ∧ (z = y ∨ pair z y ∈ D) := by
  obtain ⟨j,jm,f,fm,s,fn,⟨w,_,v,e⟩,k,a⟩ := h
  have i := (num_step.{u} n).1
  obtain ⟨z,p,_⟩ := fn.2 _ (s.2.1 _ i)
  have zx := (pair_mem_prod.mp (fn.1 p)).2
  have yx := (pair_mem_prod.mp (fn.1 k)).2
  have nm := W.down jm s.1
  refine ⟨_,zx,?_,a _ (s.2.1 _ i) _ s.1 (num_step n) _ zx _ yx p k⟩
  have a0 : num.{u} 0 ∈ num (n+1) := digit_lt (Nat.zero_lt_succ n)
  have w0 : w ∈ num (n+1) := (zero_unique v).symm ▸ a0
  have xx := (pair_mem_prod.mp (fn.1 e)).2
  refine ⟨_,nm,_,inter_mem W fm (W.prod nm xm),num_step n,
    ⟨fun _ t => (mem_inter.mp t).2,?_⟩,
    ⟨_,w0,v,mem_inter.mpr ⟨e,pair_mem_prod.mpr ⟨w0,xx⟩⟩⟩,
    mem_inter.mpr ⟨p,pair_mem_prod.mpr ⟨i,zx⟩⟩,?_⟩
  · intro b l
    obtain ⟨u,q,_⟩ := fn.2 b (s.2.1 _ l)
    exact ⟨u,mem_inter.mpr ⟨q,pair_mem_prod.mpr ⟨l,(pair_mem_prod.mp (fn.1 q)).2⟩⟩,
      fun _ t => (fn.2 _ (s.2.1 _ l)).unique (mem_inter.mp t).1 q⟩
  exact fun _ l _ q h _ m _ n r p => a _ (s.2.1 _ l) _ (s.2.1 _ q) h _ m _ n
    (mem_inter.mp r).1 (mem_inter.mp p).1
end MixedBV.Ground.Relative.Native.Signed.Fusion.Routes
end
