import IU1772PaletteBoundOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.PaletteBound
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


def cards (N r : ZFSet.{u}) := ZFSet.sep (fun x => Infinite N x) r

theorem card_iff : x ∈ cards N r ↔ x ∈ r ∧ Infinite N x := mem_sep

theorem cards_mem (W : Space N) (rm : r ∈ N) : cards N r ∈ N :=
  sep_mem W rm (two rm rm) _ (Test.Infinite W input)

theorem small_cards (d : LimitBase N r O) (nf : ¬ Fixed N r) : SmallIn N r (cards N r) := by
  by_contra large
  have W := d.space
  have o := d.sing.1.1.1
  let A := cards N r
  have m := cards_mem W d.rm
  have s : A ⊆ r := fun _ k => (card_iff.mp k).1
  obtain ⟨Y,hy⟩ := W.power (W.prod d.rm m)
  let f := ranks r A Y
  have fm : f ∈ N := ranks_mem W d.rm m hy.1
  have fs : f ⊆ prod r A := rel_sub
  have z : CorrectBefore A f r := ranks_correct o ((hy.2 _).mpr ⟨fm,fs⟩)
  have fn := ranks_full d m s large fm fs z
  have inj : ∀ x y w, pair x w ∈ f → pair y w ∈ f → x = y :=
    fun _ _ _ a b => ranks_injective o z fs a b
  apply nf
  refine ⟨_,fm,⟨⟨?_,fn.2⟩,inj⟩,?_,?_⟩
  · intro x k
    obtain ⟨i,ir,j,ja,rfl⟩ := mem_prod.mp (fs k)
    exact pair_mem_prod.mpr ⟨ir,s ja⟩
  · intro t tr
    constructor
    · intro it
      have ta : t ∈ A := card_iff.mpr ⟨tr,it⟩
      by_contra no
      apply d.sing.1.1.2 _ tr
      refine ⟨_,fm,⟨?_,fn.2⟩,inj⟩
      intro w h
      obtain ⟨i,ir,x,xa,rfl⟩ := mem_prod.mp (fs h)
      have out (j) (ji : j ∈ i) (k : pair j t ∈ f) := no ⟨_,o.1 _ ir _ ji,k⟩
      have up := covers_cut o s z ir ta out
      refine pair_mem_prod.mpr ⟨ir,?_⟩
      rcases o.2.2 _ (s xa) _ tr with a|a|a
      · exact a
      · exact (no ⟨_,ir,a ▸ h⟩).elim
      exact (((z i ir x xa).mp h).2 t a ta up).elim
    rintro ⟨_,_,h⟩
    exact (card_iff.mp (pair_mem_prod.mp (fs h)).2).2
  intro i ir j jr x _ y _ p q
  have xa := (pair_mem_prod.mp (fs p)).2
  have ya := (pair_mem_prod.mp (fs q)).2
  refine ⟨fun k => ((z _ jr _ ya).mp q).1 _ k _ xa p,?_⟩
  intro k
  rcases o.2.2 _ ir _ jr with w|w|w
  · exact w
  · have e := (fn.2 _ jr).unique (w ▸ p) q
    exact (mem_asymm k (e ▸ k)).elim
  exact (mem_asymm k (((z _ ir _ xa).mp p).1 _ w _ ya q)).elim
end MixedBV.Ground.Relative.Native.Signed.Fusion.PaletteBound
end
