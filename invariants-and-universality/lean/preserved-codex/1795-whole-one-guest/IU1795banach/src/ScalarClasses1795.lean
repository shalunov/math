import ScalarSequences1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Banach
open IU1795.Ordinary.Norm
open IU1795.Ordinary.Total
open IU1795.Ordinary.Linear
open IU1795.Ordinary.Scalar
open IU1795.Ordinary.Size
open IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}}

variable {S₀ F₀ R₀ T₀ Z₀ δ₀ : S.{u}}

variable {L : Line V N X} {ops : Operations L} {R₁ : Rules c W N}
    {x₀ y₀ z₀ : Site W →₀ ℝ}
variable {k : ℕ} {r₁ r₂ : ℝ} {D₁ : Coordinates R₁ ops U}
variable {p Γ : S.{u}}

open scoped Classical
variable {T₁ ν mapping base test : S.{u}} {l : Digit.{u} k → S.{u}}

open Filter Topology
variable {α : Type (u+2)} [NormedAddCommGroup α] [NormedSpace ℝ α]
  {C₀ Y₀ B₀ : S.{u}}

variable (d₁ : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α))
  (q : Seqs d₁ C₀) (cl : Classes d₁ q Y₀)

variable (u₁ : ActionOn L d₁ h)
include u₁ cl

theorem scaleTotal (c : Frame V m) (ha : a ∈ X) (hb : b ∈ Y₀) :
    ∃ d ∈ Y₀, ScaleClass O U h a b d := by
  obtain ⟨f,hf⟩ := cl.repr _ hb
  have s := ((cl.mem _ hb _).mp hf).1
  have fn := q.fn _ s
  obtain ⟨_,_,sq,act⟩ := u₁.graph
  have rel : Relation c (ScalePoint U h a f) :=
    fun i z => scalePointD d₁ u₁ (con c (c.down L.inside ha)) (con c (c.down q.inside s)) i z
  have maps : MapsTo O U (ScalePoint U h a f) := by
    intro i hi
    obtain ⟨x,hx,u⟩ := (fn.2 _ hi).1
    obtain ⟨z,hz,w⟩ := (act.2 _ ((prodPair sq).mpr ⟨ha,hx⟩)).1
    have det (d) (r : ScalePoint U h a f i d) : pairSet (pairSet a x) d ∈ h := by
      obtain ⟨_,_,u',r⟩ := r
      exact (shift (pairSet_congr (.refl _) (unique fn u u'))).mpr r
    exact ⟨⟨_,hz,_,hx,u,w⟩,fun _ _ _ _ l r => unique act (det _ l) (det _ r)⟩
  obtain ⟨g,hg,gn,r⟩ := rel.graph d₁.omega d₁.space maps
  have u : ScaleSeq O U h a f g := fun _ hi _ hz => (r _ hi _ hz).mp
  obtain ⟨d,hd,v,_⟩ := realize d₁ q cl hg gn (scaleLimit d₁ q u₁ s gn u)
  exact ⟨_,hd,_,hf,_,v,u⟩

theorem classAction (c : Frame V m)
    (d₂ : Evaluation V N Y₀ P₀ E₀ A₀ I₀ Z₀ δ₀ (normAddGroupNorm α)) (eq : d₂.val = cl.val) :
    ∃ g, ActionOn L d₂ g := by
  obtain ⟨P',hp,sq⟩ := c.prod L.inside cl.inside
  let r := fun (t z : S.{u}) => ∃ a ∈ X, ∃ b ∈ Y₀, t.Equiv (pairSet a b) ∧ ScaleClass O U h a b z
  have rel : Relation c r := fun l d => (con c L.inside).some ((con c cl.inside).some
    ((l.wk.wk.eq ((var c).wk.pair (var c))).and
      (scaleClassD d₁ u₁ (var c).wk (var c) d.wk.wk)))
  have det (a) (ha : a ∈ X) (b) (hb : b ∈ Y₀) (z) (hz : z ∈ Y₀) (x) (u : x.Equiv (pairSet a b))
      (s : r x z) : cl.val z = L.val a • cl.val b := by
    obtain ⟨i,hi,j,hj,k,v⟩ := s
    obtain ⟨l,t⟩ := groundPair_inj (u.symm.trans k)
    rw [(L.eq ha hi).mp l,(faithful d₁ q cl hb hj).mp t]
    exact scaleVal d₁ q cl u₁ hj hz v
  have maps : MapsTo P' Y₀ r := by
    intro x hx
    obtain ⟨a,ha,b,hb,u⟩ := (sq _).mp hx
    obtain ⟨d,hd,v⟩ := scaleTotal d₁ q cl u₁ c ha hb
    exact ⟨⟨_,hd,_,ha,_,hb,u,v⟩,fun _ hl _ hr l t =>
      (faithful d₁ q cl hl hr).mpr ((det _ ha _ hb _ hl _ u l).trans (det _ ha _ hb _ hr _ u t).symm)⟩
  obtain ⟨g,hg,fn,l⟩ := rel.graph hp cl.inside maps
  refine ⟨_,hg,⟨_,hp,sq,fn⟩,fun a b d e => ?_⟩
  obtain ⟨hx,hd⟩ := typed fn e
  obtain ⟨ha,hb⟩ := (prodPair sq).mp hx
  rw [eq]
  exact det _ ha _ hb _ hd _ (.refl _) ((l _ hx _ hd).mp e)

end IU1795.Ordinary.Banach
end
