import OrderCompletion1795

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

variable {z₀ : S.{u}} (L : Line V N X)

def Unary (f : S.{u}) (F : ℝ → ℝ) :=
  f ∈ V ∧ SetFunction X X f ∧ ∀ a b, pairSet a b ∈ f → L.val b = F (L.val a)

theorem invGraph (c : Frame V m) (codes : Boxes V N (fun x _ => x⁻¹) R₀)
    (mul : Op L P g (· * ·)) (sq : squareSet X P)
    (hz : z₀ ∈ X) (zero : L.val z₀ = 0) (ho : i ∈ X) (one : L.val i = 1) :
    ∃ f, Unary L f (·⁻¹) := by
  let r (x y : S.{u}) := (x.Equiv z₀ ∧ y.Equiv z₀) ∨ pairSet (pairSet x y) i ∈ g
  have rel : Relation c r := fun x y =>
    ((x.eq (con c (c.down L.inside hz))).and (y.eq (con c (c.down L.inside hz)))).or
      ((con c mul.1).edge (x.pair y) (con c (c.down L.inside ho)))
  have det (x) (hx : x ∈ X) (y) (hy : y ∈ X) (u : r x y) : L.val y = (L.val x)⁻¹ := by
    rcases u with ⟨a,b⟩|h
    · rw [(L.eq hx hz).mp a,(L.eq hy hz).mp b,zero,inv_zero]
    exact eq_inv_of_mul_eq_one_right ((mul.2.2 _ _ _ h).symm.trans one)
  have maps : MapsTo X X r := by
    intro x hx
    refine ⟨?_,fun _ a _ b u v => (L.eq a b).mpr ((det _ hx _ a u).trans (det _ hx _ b v).symm)⟩
    by_cases h : L.val x = 0
    · exact ⟨_,hz,.inl ⟨(L.eq hx hz).mpr (h.trans zero.symm),.refl _⟩⟩
    obtain ⟨y,hy,u,_⟩ := closeAt c L codes hx hx (continuousAt_fst.inv₀ h)
    obtain ⟨t,ht,w⟩ := (mul.2.1.2 _ ((prodPair sq).mpr ⟨hx,hy⟩)).1
    have v := (L.eq ht ho).mpr (by simp only [mul.2.2 _ _ _ w,u,mul_inv_cancel₀ h,one])
    exact ⟨_,hy,.inr ((PSet.Mem.congr_left (pairSet_congr (.refl _) v)).mp w)⟩
  obtain ⟨f,hf,fn,h⟩ := rel.graph L.inside L.inside maps
  exact ⟨_,hf,fn,fun _ _ u => det _ (typed fn u).1 _ (typed fn u).2
    ((h _ (typed fn u).1 _ (typed fn u).2).mp u)⟩

theorem negGraph (c : Frame V m) (minus : Op L P g (· - ·)) (sq : squareSet X P)
    (hz : z₀ ∈ X) (zero : L.val z₀ = 0) : ∃ f, Unary L f Neg.neg := by
  have rel : Relation c (fun a b => pairSet (pairSet z₀ a) b ∈ g) :=
    fun x y => (con c minus.1).edge ((con c (c.down L.inside hz)).pair x) y
  obtain ⟨f,hf,fn,u⟩ := rel.graph L.inside L.inside
    (fun _ h => minus.2.1.2 _ ((prodPair sq).mpr ⟨hz,h⟩))
  refine ⟨_,hf,fn,fun a b e => ?_⟩
  have read := minus.2.2 _ _ _ ((u _ (typed fn e).1 _ (typed fn e).2).mp e)
  simpa only [zero,zero_sub] using read

end IU1795.Ordinary.Scalar
end
