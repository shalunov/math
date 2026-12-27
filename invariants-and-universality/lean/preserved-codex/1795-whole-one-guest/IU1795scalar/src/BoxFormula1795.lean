import RationalBoxes1795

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

def Holds (O R₀ x y i : S.{u}) :=
  ∃ a ∈ O, a ∈ x ∧ ∃ b ∈ O, b ∉ x ∧ ∃ d ∈ O, d ∈ y ∧
    ∃ e ∈ O, e ∉ y ∧ box a b d e i ∈ R₀

theorem holdsD (ho : O ∈ V) (hr : R₀ ∈ V) (a : T c R x) (b : T c R y) (t : T c R z) :
    D c R (fun r => Holds O R₀ (x r) (y r) (z r)) :=
  (con c ho).some (((var c).mem a.wk).and ((con c ho).some
    (((var c).mem a.wk.wk).neg.and ((con c ho).some
      (((var c).mem b.wk.wk.wk).and ((con c ho).some (((var c).mem b.wk.wk.wk.wk).neg.and
        ((con c hr).edge (((var c).wk.wk.wk.pair (var c).wk.wk).pair
          ((var c).wk.pair (var c))) t.wk.wk.wk.wk))))))))

variable {F : ℝ → ℝ → ℝ} {l l' : ℝ}

theorem holdsIff (codes : Boxes V N F R₀) (u : Lower N a l) (v : Lower N b l')
    (h : ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (l,l')) (r : ℚ) :
    Holds O R₀ a b (rat N r) ↔ (r:ℝ) < F l l' := by
  constructor
  · rintro ⟨s,_,hs,t,_,ht,i,_,hi,j,_,hj,w⟩
    obtain ⟨x,y,z,e,k,q,p⟩ := (codes.2 _).mp w
    obtain ⟨m,f⟩ := groundPair_inj p
    obtain ⟨g,d⟩ := groundPair_inj m
    obtain ⟨x₀,y₀⟩ := groundPair_inj g
    obtain ⟨z₀,e₀⟩ := groundPair_inj d
    rw [ratEq f]
    exact q _ _ ((u.atRat x₀).mp hs).le (le_of_not_gt fun a => ht ((u.atRat y₀).mpr a))
      ((v.atRat z₀).mp hi).le (le_of_not_gt fun a => hj ((v.atRat e₀).mpr a))
  intro lt
  obtain ⟨x,y,z,e,hx,hy,hz,he,q⟩ := rectangleTest h lt
  exact ⟨_,ratIn N x,(u.2 _).mpr hx,_,ratIn N y,fun h => hy.not_gt ((u.2 _).mp h),
    _,ratIn N z,(v.2 _).mpr hz,_,ratIn N e,fun h => he.not_gt ((v.2 _).mp h),
    (codes.2 _).mpr ⟨x,y,z,e,r,q,.refl _⟩⟩

theorem closeAt (c : Frame V m) (L : Line V N X) (codes : Boxes V N F R₀)
    (ha : a ∈ X) (hb : b ∈ X)
    (h : ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (L.val a,L.val b)) :
    ∃ d ∈ X, L.val d = F (L.val a) (L.val b) ∧ ∀ i ∈ O, i ∈ d ↔ Holds O R₀ a b i := by
  obtain ⟨d,hd,t⟩ := separate c L.omega (Holds O R₀ a b)
    (holdsD L.omega codes.1 (con c (c.down L.inside ha)) (con c (c.down L.inside hb)) (var c))
  have r (i) (hi : i ∈ O) := (t i).trans (and_iff_right hi)
  have read : Lower N d (F (L.val a) (L.val b)) := ⟨fun _ h => ((t _).mp h).1,
    fun i => (r _ (ratIn N i)).trans (holdsIff codes (L.reads _ ha) (L.reads _ hb) h i)⟩
  have ok := (L.all _ hd).mpr ⟨_,read⟩
  exact ⟨_,ok,(L.reads _ ok).unique read,r⟩

end IU1795.Ordinary.Scalar
end
