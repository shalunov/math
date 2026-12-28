import IU1772JumpsSegment
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Jumps
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (d₀ : Data M D L V T E J X Y) (om : O ∈ M) (o : Digits O)
local notation "φ" => StationCode.code (Data.space d₀) om o
local notation "Allowed" => Data.choices M D L V T E X Y
local notation "Ord₀" => Data.ordering M D L V T E X Y
local notation "Res" => reservoir X Y
local notation "Fam" => Family (Data.space d₀) φ (D \ S) L V T E Res Allowed Ord₀ O A
local notation "Pool" => SiteFamily.pool X Y Ξ
local notation "V₁" => rangeSet D Res Pool
local notation "Y₁" => domain M D Res Allowed S F Pool
local notation "Z₁" => order M D Res Ord₀ S F Pool
variable (B : GroundZF M)
include B in
theorem below_case (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G)
    (rm : r ∈ M) (ir : Infinite M r) (sm : s ∈ M) (rs : Next M r s)
    (k : ¬ RangeAt D V r) (rl : r ∈ L) :
    PowerSize (extension b₀.forcing G) r s ∨
      ∃ H ∈ M, H ⊆ D ∧ Limit H ∧ Early L V T E H r ∧ Accum L V T E H r := by
  have W := d₀.space
  obtain ⟨i,hi,n,t,e,l,v,u⟩ := first_large d₀ rl
  obtain ⟨dn,rn,_⟩ := d₀.true_labels hi l
  by_cases ne : Nonvoid i
  · by_cases lim : Limit i
    · have im := W.down d₀.dom hi
      have sub : i ⊆ D := (rn.1.1.sub dn).1 _ hi
      by_cases ac : Accum L V T E i r
      · exact .inr ⟨i,im,sub,lim,u,ac⟩
      exact .inl (small_segment d₀ om o hi l B h b₀ sr f g rm ir sm rs k v im sub
        (bounded_size d₀ om o h b₀ sr f im sub lim rm ir ac))
    exact .inl (successor_segment d₀ om o hi l B h b₀ sr f g rm ir sm rs k v u ne lim)
  have q : i = ∅ := (eq_empty _).mpr (fun _ m => ne ⟨_,m,rfl⟩)
  have j := ((Tails.initial d₀ om o B h b₀ sr f).2.2 n t e (q ▸ l)).2 G g
  obtain ⟨x,_,p,w⟩ := h.gch r rm ir
  have y := next_unique rs p
  subst x
  exact .inl (same_power W (generic_space B g)
    (ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g) j.1
    (W.down d₀.bound l.1) dn hi v w)
include B in
theorem all_cases (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G)
    (rm : r ∈ M) (ir : Infinite M r) (sm : s ∈ M) (rs : Next M r s)
    (k : ¬ RangeAt D V r) :
    PowerSize (extension b₀.forcing G) r s ∨
      ∃ H ∈ M, H ⊆ D ∧ Limit H ∧ Early L V T E H r ∧ Accum L V T E H r := by
  by_cases m : r ∈ L
  · exact below_case d₀ om o B h b₀ sr f g rm ir sm rs k m
  by_cases v : L ∈ r
  · exact .inl (high d₀ om o B h b₀ sr f g rm ir v sm rs).2.2
  have eq : r = L := by
    by_contra ne
    rcases comparable ir.1.1 d₀.ordinal with u|u
    · exact m (ord_cut ir.1.1 d₀.ordinal u ne)
    exact v (ord_cut d₀.ordinal ir.1.1 u (Ne.symm ne))
  subst r
  have z := (Tails.initial d₀ om o B h b₀ sr f).2.1
  refine .inr ⟨D,d₀.dom,fun _ a => a,⟨⟨_,z,rfl⟩,?_⟩,?_,?_⟩
  · intro i hi
    obtain ⟨_,_,_,l⟩ := d₀.labels hi
    exact ⟨_,next_index d₀ hi l,mem_insert _ _⟩
  · intro i hi n t e l
    exact d₀.ordinal.1 _ l.1
  intro x xl
  obtain ⟨i,hi,n,t,e,l,m,_⟩ := first_large d₀ xl
  exact ⟨i,hi,n,t,e,l,m⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Jumps
end
