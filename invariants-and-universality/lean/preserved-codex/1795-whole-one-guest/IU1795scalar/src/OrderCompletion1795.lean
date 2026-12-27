import LineOperations1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Scalar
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

variable (L : Line V N X)

def Ordered (s : S.{u}) :=
  s ∈ V ∧ ∀ x y, pairSet x y ∈ s ↔ x ∈ X ∧ y ∈ X ∧ L.val x < L.val y

def OrderComplete :=
  ∀ s ∈ V, Normalize.sub s X → (∃ x, x ∈ s) →
    (∃ b ∈ X, ∀ x ∈ s, L.val x ≤ L.val b) →
      ∃ a ∈ X, (∀ x ∈ s, L.val x ≤ L.val a) ∧
        ∀ b ∈ X, (∀ x ∈ s, L.val x ≤ L.val b) → L.val a ≤ L.val b

theorem lessIff (ha : a ∈ X) (hb : b ∈ X) :
    (∃ i ∈ b, i ∉ a) ↔ L.val a < L.val b := by
  constructor
  · rintro ⟨i,h,u⟩
    obtain ⟨r,e⟩ := enumRat N ((L.reads _ hb).1 _ h)
    exact lt_of_le_of_lt (le_of_not_gt (fun v => u (((L.reads _ ha).atRat e).mpr v)))
      (((L.reads _ hb).atRat e).mp h)
  intro lt
  obtain ⟨q,l,r⟩ := exists_rat_btwn lt
  exact ⟨_,((L.reads _ hb).2 _).mpr r,fun h => l.not_gt (((L.reads _ ha).2 _).mp h)⟩

theorem ordering (c : Frame V m) : ∃ s, Ordered L s := by
  have rel : Relation c (fun a b => ∃ i ∈ b, i ∉ a) :=
    fun a b => b.some ((var c).mem a.wk).neg
  obtain ⟨s,hs,u⟩ := rel.collect L.inside L.inside
  exact ⟨_,hs,fun _ _ => (memberPair u).trans (and_congr_right fun ha =>
    and_congr_right fun hb => lessIff L ha hb)⟩

theorem leastUpper (c : Frame V m) : OrderComplete L := by
  rintro s hs sub ⟨x,hx⟩ ⟨b,_,upper⟩
  let t := {z : ℝ | ∃ y ∈ s, z = L.val y}
  have ne : t.Nonempty := ⟨_,x,hx,rfl⟩
  have bound : BddAbove t := by
    refine ⟨L.val b,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact upper _ hy
  obtain ⟨u,hu,h⟩ := separate c L.omega (fun i => ∃ y ∈ s, i ∈ y)
    ((con c hs).some ((var c).wk.mem (var c)))
  have read : Lower N u (sSup t) := by
    refine ⟨fun _ z => ((h _).mp z).1,fun i => ?_⟩
    rw [h,and_iff_right (ratIn N i)]
    constructor
    · rintro ⟨y,hy,w⟩
      exact (((L.reads _ (sub _ hy)).2 i).mp w).trans_le (le_csSup bound ⟨_,hy,rfl⟩)
    intro lt
    obtain ⟨_,⟨y,hy,rfl⟩,v⟩ := exists_lt_of_lt_csSup ne lt
    exact ⟨_,hy,((L.reads _ (sub _ hy)).2 i).mpr v⟩
  have z := (L.all _ hu).mpr ⟨_,read⟩
  refine ⟨_,z,?_⟩
  rw [(L.reads _ z).unique read]
  refine ⟨fun y hy => le_csSup bound ⟨_,hy,rfl⟩,fun d _ r => csSup_le ne ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact r _ hy

end IU1795.Ordinary.Scalar
end
