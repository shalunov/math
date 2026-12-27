import DyadicRationals1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Norm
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

theorem upperMap (c : Frame V m) (L : Line V N X) (q : Thresholds V N Γ) :
    ∃ Z ∈ V, ∃ g ∈ V, SetFunction X Z g ∧
      ∀ x t, pairSet x t ∈ g → 0 ≤ L.val x → Strict N t (L.val x) := by
  obtain ⟨P,hP,sq⟩ := c.prod L.omega L.omega
  obtain ⟨Z,hZ,u⟩ := c.power hP
  let r := fun (x t : S.{u}) => ∀ i ∈ P, i ∈ t ↔ Under O Γ x i
  have rel : Relation c (Under O Γ) := fun x i =>
    (con c L.omega).some (((var c).mem x.wk).neg.and ((con c q.inside).edge (var c) i.wk))
  have form : Relation c r := fun x t =>
    (con c hP).all (((var c).mem t.wk).bi (rel x.wk (var c)))
  have sub (t) (ht : t ∈ Z) := PSet.subset_iff.mp ((u _ (c.down hZ ht)).mp ht)
  have maps : MapsTo X Z r := by
    intro x hx
    obtain ⟨t,ht,h⟩ := separate c hP (Under O Γ x) (rel (con c (c.down L.inside hx)) (var c))
    refine ⟨⟨_,(u _ ht).mpr (PSet.subset_iff.mpr fun _ z => ((h _).mp z).1),
      fun i hi => (h i).trans (and_iff_right hi)⟩,fun a ha b hb l r => PSet.Mem.ext fun i => ?_⟩
    exact ⟨fun h => (r _ (sub _ ha h)).mpr ((l _ (sub _ ha h)).mp h),
      fun h => (l _ (sub _ hb h)).mpr ((r _ (sub _ hb h)).mp h)⟩
  obtain ⟨g,hg,fn,h⟩ := form.graph L.inside hZ maps
  refine ⟨_,hZ,_,hg,fn,fun x t e pos => ?_⟩
  obtain ⟨hx,ht⟩ := typed fn e
  have read (a b : ℕ) := ((h _ hx _ ht).mp e _ ((prodPair sq).mpr ⟨N.mem a,N.mem b⟩)).trans
    (underIff q (L.reads _ hx) a b)
  refine ⟨?_,read⟩
  intro z h
  obtain ⟨i,hi,j,hj,v⟩ := (sq _).mp (sub _ ht h)
  obtain ⟨a,x⟩ := N.enum _ hi
  obtain ⟨b,y⟩ := N.enum _ hj
  have w := v.trans (pairSet_congr x y)
  have u := pos.trans_lt ((read a b).mp ((PSet.Mem.congr_left w).mp h))
  exact ⟨a,b,Nat.pos_of_ne_zero (fun z => by simp [dyad,z] at u),w⟩

end IU1795.Ordinary.Norm
end
