import IU1772PalettesProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Diagonals
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


def Squares (N r : ZFSet.{u}) := ∀ b ∈ r, Infinite N b → Below N (prod b b) b

theorem squares {P : InternalForcing M} {G : Set P.Conditions}
    (B : GroundZF M) (z : CollectionZF M) (h : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (g : Generic P G) (pr : Preserves M (extension P G)) (rm : r ∈ extension P G) :
    Squares (extension P G) r := by
  have sub := ground_subset_extension P (B.basic.checkFragment P) g
  intro b br ib
  have bg := no_new_ordinals (height P B z) ((generic_space B g).down rm br) ib.1.1
  exact lift_injection sub (infinite_square (ground_space P B) h om o bg
    ⟨(pr.1 _ bg).mpr ib.1,ib.2⟩)

theorem missing (d : LimitBase N r O) (fx : Fixed N r) (xm : X ∈ N) (s : SmallIn N r X) :
    ∃ b ∈ r, Infinite N b ∧ b ∉ X := by
  by_contra! no
  obtain ⟨f,fm,inj,en,_⟩ := fx
  obtain ⟨a,ar,_,b⟩ := s
  apply d.sing.1.1.2 _ ar
  refine compose_injections d.space d.rm xm (d.space.down d.rm ar) ⟨_,fm,⟨?_,inj.1.2⟩,inj.2⟩ b
  intro v h
  obtain ⟨i,ir,j,jr,rfl⟩ := mem_prod.mp (inj.1.1 h)
  exact pair_mem_prod.mpr ⟨ir,no _ jr ((en _ jr).mpr ⟨i,ir,h⟩)⟩

theorem bigger (d : LimitBase N r O) (fx : Fixed N r) (ar : a ∈ r) :
    ∃ b ∈ r, Infinite N b ∧ a ∈ b := by
  have am := d.space.down d.rm ar
  obtain ⟨b,br,ib,v⟩ := missing d fx (insert_mem d.space am am)
    (extend_small d am (small_ordinal d ar) am)
  refine ⟨b,br,ib,?_⟩
  rcases d.sing.1.1.1.2.2 _ ar _ br with h|h|h
  · exact h
  · exact (v (mem_insert_iff.mpr (.inl h.symm))).elim
  exact (v (mem_insert_iff.mpr (.inr h))).elim

theorem same_label (d : LimitBase N r O) (ar : a ∈ r) (br : b ∈ r)
    (ia : Infinite N a) (ib : Infinite N b) (xm : X ∈ N) (ax : EqualSize N X a)
    (bx : EqualSize N X b) : a = b := by
  have W := d.space
  have am := W.down d.rm ar
  have bm := W.down d.rm br
  rcases d.sing.1.1.1.2.2 _ ar _ br with l|l|l
  · obtain ⟨f,m,i,_⟩ := ax
    exact (ib.1.2 _ l (compose_injections W bm xm am (EqualSize.reverse W xm bm bx)
      ⟨_,m,i⟩)).elim
  · exact l
  obtain ⟨f,m,i,_⟩ := bx
  exact (ia.1.2 _ l (compose_injections W am xm bm (EqualSize.reverse W xm am ax)
    ⟨_,m,i⟩)).elim
end MixedBV.Ground.Relative.Native.Signed.Fusion.Diagonals
end
