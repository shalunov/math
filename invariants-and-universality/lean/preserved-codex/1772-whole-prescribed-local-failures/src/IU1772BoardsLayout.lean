import IU1772BoardsUnion
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Boards
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
structure Layout (M C n t I a b f v c g S H : ZFSet.{u}) : Prop where
  left : Panel M C n t I a b f
  right : Panel M C n t I v c g
  common : Mutual a b f v c g
  points : S ∈ Short M n t
  slots : H ∈ Short M n (entries I t)
  first : a ⊆ S
  second : v ⊆ S
  include₁ : f ⊆ H
  include₂ : g ⊆ H
  origin : ∀ j x z, x ∈ t → pair j (image x z) ∈ H → pair j (image x z) ∈ f ∪ g
  unique : Rigid t H
  marked : Clean C t S H

theorem padded_rigid (s : f ⊆ entries I t) (h : Rigid t f) :
    Rigid t (f ∪ Extra t I f a) := by
  have sub : f ∪ Extra t I f a ⊆ entries I t :=
    fun _ k => (mem_union.mp k).elim (fun u => s u) (fun u => rel_sub u)
  have ban {j x z} (l : x ∈ t) (k : pair j (image x z) ∈ f ∪ Extra t I f a)
      (m : pair j (outside t z) ∈ f ∪ Extra t I f a) : False := by
    have v := original l k
    rcases mem_union.mp m with u|u
    · exact ne_tag l (h.1 _ _ _ _ v u)
    obtain ⟨_,_,_,w,_,eq,no⟩ := rel_pair.mp u
    exact no ⟨x,l,(pair_inj.mp eq).2 ▸ v⟩
  refine ⟨?_,fun _ _ _ _ l k m => h.2 _ _ _ _ l (original l k) (original l m)⟩
  intro j x y z k m
  have xt := (pair_mem_prod.mp (pair_mem_prod.mp (sub k)).2).1
  have yt := (pair_mem_prod.mp (pair_mem_prod.mp (sub m)).2).1
  rcases mem_insert_iff.mp xt with lx|lx <;> rcases mem_insert_iff.mp yt with ly|ly
  · exact lx.trans ly.symm
  · subst x
    exact (ban ly m k).elim
  · subst y
    exact (ban lx k m).elim
  exact h.1 _ _ _ _ (original lx k) (original ly m)

theorem layout (W : Space M) (h : Hyp M D L) (idx : Indexed M n) (reg : Regular M n)
    (tm : t ∈ M) (ot : OrdinalSet t) (im : I ∈ M) (scr : Screens M C n t I)
    (p : Panel M C n t I a b f) (q : Panel M C n t I v c g)
    (m : Mutual a b f v c g) : ∃ S H, Layout M C n t I a b f v c g S H := by
  obtain ⟨sf,fm,fs⟩ := short_iff.mp p.2.2.2.1
  obtain ⟨sg,gm,gs⟩ := short_iff.mp q.2.2.2.1
  have sub : f ∪ g ⊆ entries I t :=
    fun _ k => (mem_union.mp k).elim (fun l => sf l) (fun l => sg l)
  have um := W.union fm gm
  have su := small_union W idx.1 reg fm gm fs gs
  have r : Carries C (f ∪ g) :=
    fun _ k => (mem_union.mp k).elim (fun l => p.2.2.2.2.1 _ l) (fun l => q.2.2.2.2.1 _ l)
  obtain ⟨A,am,sa,at',safe,sep⟩ := scr _ (short_iff.mpr ⟨sub,um,su⟩) r
  let S := a ∪ v ∪ A
  obtain ⟨s₁,m₁,l₁⟩ := short_iff.mp p.1
  obtain ⟨s₂,m₂,l₂⟩ := short_iff.mp q.1
  have sm := W.union (W.union m₁ m₂) am
  have ss := small_union W idx.1 reg (W.union m₁ m₂) am (small_union W idx.1 reg m₁ m₂ l₁ l₂) sa
  have st : S ⊆ t := fun _ k => (mem_union.mp k).elim (fun u =>
    (mem_union.mp u).elim (fun l => s₁ l) (fun l => s₂ l)) (fun l => at' l)
  have a₁ : a ⊆ S := fun _ l => mem_union.mpr (.inl (mem_union.mpr (.inl l)))
  have a₂ : v ⊆ S := fun _ l => mem_union.mpr (.inl (mem_union.mpr (.inr l)))
  have a₃ : A ⊆ S := fun _ l => mem_union.mpr (.inr l)
  have ta : touch (f ∪ g) t ⊆ S := by
    intro z l
    obtain ⟨zt,u,k,v⟩ := mem_sep.mp l
    rcases mem_union.mp k with w|w
    · exact a₁ (p.2.2.2.2.2.2.1 (mem_sep.mpr ⟨zt,u,w,v⟩))
    exact a₂ (q.2.2.2.2.2.2.1 (mem_sep.mpr ⟨zt,u,w,v⟩))
  have ex := extra_small W h idx reg tm im um sm su ss
  have xm := extra_mem W tm im um sm
  let H := (f ∪ g) ∪ Extra t I (f ∪ g) S
  have sh : H ⊆ entries I t :=
    fun _ k => (mem_union.mp k).elim (fun l => sub l) (fun l => rel_sub l)
  refine ⟨S,H,p,q,m,short_iff.mpr ⟨st,sm,ss⟩,
    short_iff.mpr ⟨sh,W.union um xm,small_union W idx.1 reg um xm su ex⟩,a₁,a₂,
    fun _ l => mem_union.mpr (.inl (mem_union.mpr (.inl l))),
    fun _ l => mem_union.mpr (.inl (mem_union.mpr (.inr l))),
    fun _ _ _ l u => original l u,padded_rigid sub (union_rigid ot p q m),
    touches_extra ta,rectangular sub st,?_,?_⟩
  · exact fun _ _ _ k v _ w l => a₃ (safe _ _ _ (original v k) v _ w l)
  exact fun _ _ u v l _ k _ x _ y r s => a₃ (sep _ _ (uses_iff.mp u) (uses_iff.mp v) l
    _ k _ x _ y r s)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Boards
end
