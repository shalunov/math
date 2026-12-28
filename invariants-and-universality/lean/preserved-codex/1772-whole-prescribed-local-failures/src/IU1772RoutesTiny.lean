import IU1772PaletteBoundProduct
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


def el (T : ZFSet.{u}) : Set ZFSet.{u} := {x | x ∈ T}

theorem num_finite (n : Nat) : (el (num.{u} n)).Finite := by
  induction n with
  | zero =>
    have e : el (num.{u} 0) = ∅ := by
      ext x
      exact iff_of_false (notMem_empty _) id
    rw [e]
    exact Set.finite_empty
  | succ n ih =>
    have e : el (num.{u} (n+1)) = insert (num n) (el (num n)) := by
      ext x
      exact mem_insert_iff
    rw [e]
    exact ih.insert _

theorem small_finite (h : ∃ n ∈ N, FiniteOrdinal n ∧ EqualSize N T n) :
    (el T).Finite := by
  obtain ⟨n,_,a,f,_,i,_⟩ := h
  obtain ⟨k,rfl⟩ := finite_digit a
  choose! g m using fun x (hx : x ∈ T) => (i.1.2 x hx).exists
  exact Set.Finite.of_injOn (f := g) (fun _ l => (pair_mem_prod.mp (i.1.1 (m _ l))).2)
    (fun _ l _ q e => i.2 _ _ _ (e ▸ m _ l) (m _ q)) (num_finite k)

theorem insert_equal (W : Space N) (xm : x ∈ N) (nm : n ∈ N)
    (out : x ∉ T) (nn : n ∉ n) (e : EqualSize N T n) :
    EqualSize N (insert x T) (insert n n) := by
  obtain ⟨f,m,⟨⟨sub,fn⟩,i⟩,onto⟩ := e
  refine ⟨_,insert_mem W (W.pairing xm nm) m,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro z k
    rcases mem_insert_iff.mp k with rfl|k
    · exact pair_mem_prod.mpr ⟨mem_insert _ _,mem_insert _ _⟩
    obtain ⟨a,l,b,q,rfl⟩ := mem_prod.mp (sub k)
    exact pair_mem_prod.mpr ⟨mem_insert_of_mem _ l,mem_insert_of_mem _ q⟩
  · intro a h
    rcases mem_insert_iff.mp h with rfl|h
    · refine ⟨n,mem_insert _ _,?_⟩
      intro y k
      rcases mem_insert_iff.mp k with e|e
      · exact (pair_inj.mp e).2
      exact (out (pair_mem_prod.mp (sub e)).1).elim
    obtain ⟨b,k,q⟩ := fn a h
    refine ⟨b,mem_insert_of_mem _ k,?_⟩
    intro y t
    rcases mem_insert_iff.mp t with e|e
    · exact (out ((pair_inj.mp e).1 ▸ h)).elim
    exact q y e
  · intro a b j p q
    rcases mem_insert_iff.mp p with e|e <;> rcases mem_insert_iff.mp q with l|l
    · exact (pair_inj.mp e).1.trans (pair_inj.mp l).1.symm
    · exact (nn ((pair_inj.mp e).2 ▸ (pair_mem_prod.mp (sub l)).2)).elim
    · exact (nn ((pair_inj.mp l).2 ▸ (pair_mem_prod.mp (sub e)).2)).elim
    exact i _ _ _ e l
  intro j h
  rcases mem_insert_iff.mp h with rfl|h
  · exact ⟨_,mem_insert _ _,mem_insert _ _⟩
  obtain ⟨a,k,q⟩ := onto j h
  exact ⟨_,mem_insert_of_mem _ k,mem_insert_of_mem _ q⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Routes
end
