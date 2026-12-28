import IU1772WalkMarksRibbon
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.WalkMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def History (Q : InternalForcing N) (H S v b w c Z : ZFSet.{u}) (q : Q.Conditions) :=
  ∀ x ∈ S, x ∈ Z → ∃ r : Q.Conditions, Q.le q r ∧ Stand H S (insert x x) v b w c r.val

variable (Q : InternalForcing N)
local notation "Q₁" => InternalForcing.carrier Q
local notation "O₁" => InternalForcing.orderCode Q
local notation "R₁" => Ribbon I Q₁ F H S v b w c
local notation "St" => Stand H S
local notation "StepR" => Through Q₁ O₁

theorem earlier (o : OrdinalSet I) (oz : OrdinalSet Z)
    (sf : Sorted I S F) (sub : i ⊆ I) (l : ∀ j ∈ i, ∀ z, pair j z ∈ F → z ∈ Z)
    (cov : ∀ z ∈ S, z ∈ Z → ∃ j ∈ i, pair j z ∈ F)
    (p : Q.Conditions) (empty : ∀ a, Under p.val a)
    (shape : Shaped Q₁) (cl : ExactClosed Q n) (hi : i ∈ n)
    (fm : f ∈ N) (g : Governed i Q₁ f (StepR p.val R₁)) :
    ∃ q : Q.Conditions, Q.le q p ∧ Under q.val Z ∧ History Q H S v b w c Z q ∧
      ∀ j ∈ i, ∀ x ∈ Q₁, pair j x ∈ f → pair q.val x ∈ O₁ := by
  by_cases non : ∃ j, j ∈ i
  case neg =>
    refine ⟨p,Q.refl p,empty _,?_,fun j h => (non ⟨j,h⟩).elim⟩
    intro x xs xz
    obtain ⟨j,k,_⟩ := cov x xs xz
    exact (non ⟨j,k⟩).elim
  have points (j : El i) : ∃ z : Q.Conditions, pair j.val z.val ∈ f := by
    obtain ⟨z,k,_⟩ := g.1.2 _ j.property
    exact ⟨⟨z,(pair_mem_prod.mp (g.1.1 k)).2⟩,k⟩
  choose a h using points
  have enc : Encoded N (fun j => (a j).val) :=
    ⟨f,fm,fun j _ => ⟨fun k => (g.1.2 _ j.property).unique k (h j),fun eq => eq.symm ▸ h j⟩⟩
  have le (j k : El i) (kj : k.val ∈ j.val) : Q.le (a j) (a k) :=
    (g.2 _ j.property _ (h j)).2.2 _ kj _ (a k).property
      (part_pair.mpr ⟨h k,kj,(a k).property⟩)
  have cmp (j k : El i) : Q.le (a j) (a k) ∨ Q.le (a k) (a j) := by
    rcases o.2.2 _ (sub j.property) _ (sub k.property) with r|r|r
    · exact .inr (le k j r)
    · rw [show j = k from Subtype.ext r]
      exact .inl (Q.refl _)
    exact .inl (le j k r)
  obtain ⟨q,d,ver,mar⟩ := cl _ hi a enc cmp
  obtain ⟨k,hk⟩ := non
  let k' : El i := ⟨k,hk⟩
  refine ⟨q,Q.trans (d k') (g.2 k hk _ (h k')).1,?_,?_,?_⟩
  · refine gathered (v := fun j => (a j).val) shape q.property
      (fun _ => (ver _).mp) (fun _ => (mar _).mp) ?_
    intro j
    obtain ⟨_,_,y,_,e,t'⟩ := rel_pair.mp (g.2 _ j.property _ (h j)).2.1
    have yz := l _ j.property _ e
    refine under_mono (y := Z) ?_ t'.1
    exact fun _ r => (mem_insert_iff.mp r).elim
      (fun u => u.symm ▸ yz) (fun u => oz.1 _ yz _ u)
  · intro x xs xz
    obtain ⟨j,hj,pj⟩ := cov x xs xz
    let j' : El i := ⟨j,hj⟩
    obtain ⟨_,_,y,_,e,t'⟩ := rel_pair.mp (g.2 _ hj _ (h j')).2.1
    obtain rfl := (sf.1.2 _ (sub hj)).unique e pj
    exact ⟨a j',d j',t'⟩
  intro j m z _ k
  rw [(g.1.2 j m).unique k (h ⟨j,m⟩)]
  exact d ⟨j,m⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.WalkMarks
end
