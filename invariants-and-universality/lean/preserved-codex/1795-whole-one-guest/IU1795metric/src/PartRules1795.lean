import Sites1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

/-- A piece is a set of coordinates in one block. Its arity fixes the weight. -/
structure Rules (c : Frame V m) (W : S.{u}) (N : Clock O) where
  omega : O ∈ V
  down : ∀ n ∈ O, Normalize.sub n O
  inside : W ∈ V
  deg : Site W → ℕ
  pos : ∀ i, 0 < deg i
  good : S.{u} → S.{u} → Prop
  form : Relation c good
  single : ∀ x : Site W, ∃ d ∈ V, good (N.tick (deg x)) d ∧ rep x ∈ d
  arity : ∀ n d, good n d → ∀ i : Site W, rep i ∈ d → n.Equiv (N.tick (deg i))
  shrink : ∀ n d, good n d → ∀ t ∈ V, Normalize.sub t d → good n t

variable (L : Rules c W N)

def allowed (t : Finset (Site W)) :=
  ∃ n ∈ O, ∃ d ∈ V, L.good n d ∧ ∀ i ∈ t, rep i ∈ d

theorem allowedOne (i : Site W) : allowed L {i} := by
  obtain ⟨d,hd,p,h⟩ := L.single i
  exact ⟨_,N.mem _,_,hd,p,fun j hj => (Finset.mem_singleton.mp hj).symm ▸ h⟩

def fee (n : ℕ) : ℝ := (n : ℝ) ^ (-(1/2 : ℝ))

theorem fee_pos (i : Site W) : 0 < fee (L.deg i) := by
  have h := L.pos i
  unfold fee
  positivity

def Coin (V W v d : S.{u}) :=
  (∃ x ∈ d, x ∈ W) ∧ ∀ x ∈ d, x ∈ W ∧ ∃ y ∈ V, pairSet x y ∈ v

def Counted (V s d : S.{u}) :=
  ∃ f ∈ V, Injection s d f ∧ ∀ x ∈ d, ∃ i ∈ s, pairSet i x ∈ f

def Apart (V O g i d : S.{u}) :=
  ∀ j ∈ O, ¬j.Equiv i → ∀ t ∈ V, pairSet j t ∈ g → ∀ x ∈ d, x ∉ t

def Line (v g z : S.{u}) :=
  ∃ i ∈ O, ∃ n ∈ O, ∃ s ∈ O, z.Equiv (tagPrice i n s) ∧
    ∃ d ∈ V, pairSet i d ∈ g ∧ L.good n d ∧ Coin V W v d ∧ Counted V s d ∧ Apart V O g i d

def Record (v r : S.{u}) := ∃ g ∈ V, ∀ z ∈ r, Line L v g z

theorem coinD (hw : W ∈ V) (a : T c R x) (b : T c R y) :
    D c R (fun w => Coin V W (x w) (y w)) :=
  (b.some ((var c).mem (con c hw))).and
    (b.all (((var c).mem (con c hw)).and (a.wk.wk.edge (var c).wk (var c)).existsV))

theorem countedD (a : T c R x) (b : T c R y) :
    D c R (fun w => Counted V (x w) (y w)) :=
  ((injectionD a.wk b.wk (var c)).and
    (b.wk.all (a.wk.wk.some ((var c).wk.wk.edge (var c) (var c).wk)))).existsV

theorem apartD (ho : O ∈ V) (a : T c R x) (b : T c R y) (d : T c R z) :
    D c R (fun w => Apart V O (x w) (y w) (z w)) :=
  (con c ho).all (((var c).eq b.wk).neg.imp
    (allV ((a.wk.wk.edge (var c).wk (var c)).imp
      (d.wk.wk.all (((var c).mem (var c).wk).neg)))))

theorem lineD (a : T c R x) (b : T c R y) (d : T c R z) :
    D c R (fun w => Line L (x w) (y w) (z w)) :=
  (con c L.omega).some ((con c L.omega).some ((con c L.omega).some
    ((d.wk.wk.wk.eq ((var c).wk.wk.pair ((var c).wk.pair (var c)))).and
      ((b.wk.wk.wk.wk.edge (var c).wk.wk.wk (var c)).and
        ((L.form (var c).wk.wk (var c)).and ((coinD L.inside a.wk.wk.wk.wk (var c)).and
          ((countedD (var c).wk (var c)).and
            (apartD L.omega b.wk.wk.wk.wk (var c).wk.wk.wk (var c)))))).existsV)))

theorem recordD : Relation c (Record L) :=
  fun a b => (b.wk.all (lineD L a.wk.wk (var c).wk (var c))).existsV

end IU1795.Ordinary.Fourth
end
