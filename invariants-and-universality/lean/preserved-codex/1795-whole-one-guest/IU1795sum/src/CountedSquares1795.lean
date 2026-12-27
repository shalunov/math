import InternalDegrees1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Total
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

def Numbers (s d f : S.{u}) :=
  Injection s d f ∧ ∀ x ∈ d, ∃ i ∈ s, pairSet i x ∈ f

def Square (ops : Operations L) (v d f i z : S.{u}) :=
  ∃ a ∈ d, pairSet i a ∈ f ∧ ∃ b ∈ X, At X ops.zero v a b ∧ pairSet (pairSet b b) z ∈ ops.times

def Squares (ops : Operations L) (v d z : S.{u}) :=
  ∃ s ∈ O, ∃ f ∈ V, Numbers s d f ∧ SumOver ops s (Square ops v d f) z

theorem squareD (ops : Operations L) {a b : A → S.{u}} (v : T c R x) (d : T c R y)
    (f : T c R z) (i : T c R a) (w : T c R b) :
    D c R (fun t => Square ops (x t) (y t) (z t) (a t) (b t)) :=
  d.some ((f.wk.edge i.wk (var c)).and ((con c L.inside).some
    ((atD L.inside (c.down L.inside ops.zeroIn) v.wk.wk (var c).wk (var c)).and
      ((con c ops.mul.1).edge ((var c).pair (var c)) w.wk.wk))))

theorem squaresD (ops : Operations L) (v : T c R x) (d : T c R y) (w : T c R z) :
    D c R (fun t => Squares ops (x t) (y t) (z t)) :=
  (con c L.omega).some (((injectionD (var c).wk d.wk.wk (var c)).and
    (d.wk.wk.all ((var c).wk.wk.some ((var c).wk.wk.edge (var c) (var c).wk)))).and
      (sumOverD ops (fun t : S.{u} × S.{u} × A => Square ops (x t.2.2) (y t.2.2) t.1) (var c).wk w.wk.wk
        (squareD ops v.wk.wk.wk.wk.wk d.wk.wk.wk.wk.wk (var c).wk.wk.wk
          (var c).wk (var c)))).existsV

variable {l : Finset (Site W)}

open scoped Classical in
theorem numbering (down : ∀ n ∈ O, Normalize.sub n O) (hs : Fourth.Holds d l)
    (eq : s.Equiv (N.tick k)) (r : Numbers s d f) :
    ∃ b : Fin k → Site W, Function.Injective b ∧ Finset.univ.image b = l ∧
      ∀ i, pairSet (N.tick i.val) (rep (b i)) ∈ f := by
  classical
  have sub (a) (ha : a ∈ d) : a ∈ W := by
    obtain ⟨i,_,q⟩ := hs.1 _ ha
    exact (PSet.Mem.congr_left q).mpr (repMem _)
  choose a ha u using fun i : Fin k => (r.1.1.2 _ ((ticks down eq).mpr ⟨i,.refl _⟩)).1
  let b (i) := pt (sub _ (ha i))
  have edge (i : Fin k) : pairSet (N.tick i.val) (rep (b i)) ∈ f :=
    (PSet.Mem.congr_left (pairSet_congr (.refl _) (repPt (sub _ (ha i))))).mpr (u i)
  refine ⟨b,?_,?_,edge⟩
  · intro i j h
    exact Fin.ext (tickEq (reverseInj r.1 (edge i) (by rw [h]; exact edge j)))
  ext x
  rw [Finset.mem_image,← hs.mem]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (typed r.1.1 (edge i)).2
  intro hx
  obtain ⟨y,hy,e⟩ := r.2 _ hx
  obtain ⟨i,t⟩ := (ticks down eq).mp hy
  exact ⟨i,Finset.mem_univ _,repInj (unique r.1.1 (edge i) ((shift t).mp e))⟩

end IU1795.Ordinary.Total
end
