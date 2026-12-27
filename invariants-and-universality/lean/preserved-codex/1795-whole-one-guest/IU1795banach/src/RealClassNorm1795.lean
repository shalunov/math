import ScalarClasses1795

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
variable {α : Type (u+2)} [NormedAddCommGroup α] 
  {C₀ Y₀ B₀ : S.{u}}

variable (d₁ : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α))

def Measured (L : Line V N X) (d₁ : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α))
    (g : S.{u}) :=
  g ∈ V ∧ SetFunction U X g ∧ ∀ v d, pairSet v d ∈ g → L.val d = ‖d₁.val v‖

def LowerRadius (Γ B₀ δ Z e v i : S.{u}) :=
  ∃ t ∈ B₀, pairSet i t ∈ Γ ∧ ¬below δ Z e v t

theorem radiusIff (h : Thresholds V N Γ) (sq : squareSet O B₀)
    (hv : v ∈ U) (r : ℚ) :
    LowerRadius Γ B₀ δ Z e v (rat N r) ↔ (r:ℝ) < ‖d₁.val v‖ := by
  have l (i j) : below δ Z e v (rad N i j) ↔ ‖d₁.val v‖ < dyad i j := by
    rw [readsBelow d₁ d₁.unit hv]
    change (‖d₁.val e - d₁.val v‖ < _) ↔ _
    rw [d₁.zero,zero_sub,norm_neg]
  constructor
  · rintro ⟨t,_,z,m⟩
    obtain ⟨i,j,s,hs,u⟩ := (h.read _).mp z
    obtain ⟨eq,t'⟩ := groundPair_inj u
    have le : dyad i j ≤ ‖d₁.val v‖ := le_of_not_gt fun k => by
      obtain ⟨w,hw,g,d⟩ := (l i j).mpr k
      exact m ⟨_,hw,g,(PSet.Mem.congr_left t').mpr d⟩
    rw [ratEq eq]
    exact hs.trans_le le
  intro hr
  have get (i j) (lo : (r:ℝ) < dyad i j) (hi : dyad i j ≤ ‖d₁.val v‖) :
      LowerRadius Γ B₀ δ Z e v (rat N r) :=
    ⟨_,(prodPair sq).mpr ⟨N.mem i,N.mem j⟩,(h.read _).mpr ⟨i,j,r,lo,.refl _⟩,
      fun t => (not_lt_of_ge hi) ((l i j).mp t)⟩
  by_cases h : 0 ≤ (r:ℝ)
  · obtain ⟨i,j,_,lo,hi⟩ := dyadBetween h hr
    exact get i j lo hi.le
  exact get 0 0 (by simpa [dyad] using lt_of_not_ge h) (by simp [dyad])

theorem classNorm (c : Frame V m) (L : Line V N X) (h : Thresholds V N Γ) :
    ∃ g, Measured L d₁ g := by
  obtain ⟨B₀,hb,sq⟩ := c.prod L.omega L.omega
  have f : Relation c (LowerRadius Γ B₀ δ Z e) :=
    fun v i => (con c hb).some (((con c h.inside).edge i.wk (var c)).and
      (belowD d₁.distance d₁.values (con c (c.down d₁.space d₁.unit)) v.wk (var c)).neg)
  let r := fun (v d : S.{u}) => ∀ i ∈ O, i ∈ d ↔ LowerRadius Γ B₀ δ Z e v i
  have rel : Relation c r := fun x y => (con c L.omega).all
    (((var c).mem y.wk).bi (f x.wk (var c)))
  have read (v) (hv : v ∈ U) (d) (s : Normalize.sub d O) (t : r v d) :
      Lower N d ‖d₁.val v‖ :=
    ⟨s,fun i => (t _ (ratIn N i)).trans (radiusIff d₁ h sq hv i)⟩
  have det (v) (hv : v ∈ U) (d) (hd : d ∈ X) (t : r v d) :=
    (L.reads _ hd).unique (read _ hv _ (L.reads _ hd).1 t)
  have maps : MapsTo U X r := by
    intro v hv
    obtain ⟨d,hd,u⟩ := separate c L.omega (LowerRadius Γ B₀ δ Z e v)
      (f (con c (c.down d₁.space hv)) (var c))
    have t : r v d := fun i hi => (u i).trans (and_iff_right hi)
    have l := read _ hv _ (fun _ z => ((u _).mp z).1) t
    exact ⟨⟨_,(L.all _ hd).mpr ⟨_,l⟩,t⟩,fun _ hx _ hy x y =>
      (L.eq hx hy).mpr ((det _ hv _ hx x).trans (det _ hv _ hy y).symm)⟩
  obtain ⟨g,hg,fn,t⟩ := rel.graph d₁.space L.inside maps
  exact ⟨_,hg,fn,fun _ _ u => det _ (typed fn u).1 _ (typed fn u).2
    ((t _ (typed fn u).1 _ (typed fn u).2).mp u)⟩

end IU1795.Ordinary.Banach
end
