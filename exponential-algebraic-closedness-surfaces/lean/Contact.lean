module
public import Selector
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI
variable {n : ℕ} {V : Set (Point n)} {R : Point n → Prop}

def deform (t : ℂ) (x : Vec n) : Option (Fin n) → ℂ := fun i => i.elim t x

/-- The whole ordinary special fiber, before taking components. -/
def infinity (V : Set (Point n)) :=
  {z : Vec n | ∀ f, Poly f → (∀ t : ℂ, t ≠ 0 → ∀ p ∈ V, f (deform t (t • p.1)) = 0) →
    f (deform 0 z) = 0}

theorem infinity_cone {z : Vec n} (hz : z ∈ infinity V) (t : ℂ) (ht : t ≠ 0) :
    t • z ∈ infinity V := by
  intro f hf he
  have e (u : ℂ) (x : Vec n) : (fun i => t * deform u x i) = deform (t*u) (t • x) := by
    funext i; cases i <;> rfl
  have h := hz _ (hf.comp (fun y i => t * y i) (fun i => (Poly.c _).mul (Poly.x i))) (by
    intro u hu p hp
    rw [e,smul_smul]
    exact he _ (mul_ne_zero ht hu) p hp)
  rwa [e,mul_zero] at h

def OrdinarySplit (V : Set (Point n)) :=
  (OrdinaryTest V (infinity V) ∨ DefectOne V (infinity V)) ∧
  ∀ X ⊆ infinity V, (∀ x ∈ X, ∀ t : ℂ, t ≠ 0 → t • x ∈ X) →
    OrdinaryTest V X ∨ DefectOne V X

theorem initial_split (hr : SelectorRanks V) : OrdinarySplit V :=
  ⟨scaling_test hr _ (fun _ hx => infinity_cone hx),fun X _ => scaling_test hr X⟩

def FiberTest (W : Set (Point n)) (X : Set (Vec n)) :=
  ∀ k, 0 < k → k < n → ∀ A : Rows k n, Indep A →
    (AtLeast X (addMap A) 1 ∧ CharDim W A (k-1)) ∨ CharDim W A k

def FiberDefect (W : Set (Point n)) (X : Set (Vec n)) :=
  ∃ k, 0 < k ∧ k < n ∧ ∃ A : Rows k n, Indep A ∧ Annihilates X A ∧
    CharDim W A (k-1) ∧ ¬ CharDim W A k

def FiberSplit (V W : Set (Point n)) := ∀ X ⊆ infinity V,
  (∀ x ∈ X, ∀ t : ℂ, t ≠ 0 → t • x ∈ X) → FiberTest W X ∨ FiberDefect W X

theorem fiber_split {W : Set (Point n)} (h : OrdinarySplit V) (w : FiberModel V R W) :
    FiberSplit V W := by
  intro X hs hc
  rcases h.2 X hs hc with h|⟨k,hk,hkn,A,hi,hz,_,hn⟩
  · left
    intro k hk hkn A hi
    exact (h k hk hkn A hi).imp (fun ht => ⟨ht.1,w.defect k hk hkn A hi⟩) (w.ranks k A k).mpr
  · exact Or.inr ⟨k,hk,hkn,A,hi,hz,w.defect k hk hkn A hi,fun hd => hn ((w.ranks k A k).mp hd)⟩

def addClosure (V : Set (Point n)) : Set (Vec n) :=
  {z | ∀ f, Poly f → (∀ p ∈ V, f p.1 = 0) → f z = 0}

def Supported (B : Set (Fin n)) (a : Row n) := ∀ j, j ∉ B → a j = 0

/-- A Laurent equation in the block B, with coefficients on the additive
and earlier toric coordinates. All support terms survive generically. -/
structure BlockEquation (V : Set (Point n)) (B earlier : Set (Fin n)) where
  m : ℕ
  row : Fin m → Row n
  distinct : Function.Injective row
  supp : ∀ i, Supported B (row i)
  c : Fin m → (Coord n → ℂ) → ℂ
  poly : ∀ i, Poly (c i)
  dependsOn : ∀ i, ∀ p q : Point n, p.1 = q.1 → (∀ j ∈ earlier, p.2 j = q.2 j) →
    c i (coords p) = c i (coords q)
  nonzero : ∀ i, ∃ p ∈ V, c i (coords p) ≠ 0
  equation : ∀ p ∈ V, ∑ i, c i (coords p) * chi (row i) p.2 = 0

def Tie {B earlier : Set (Fin n)} (P : BlockEquation V B earlier)
    (a b : Fin P.m) (z : Vec n) :=
  a ≠ b ∧ (lin (P.row a) z).re = (lin (P.row b) z).re ∧
    ∀ i, (lin (P.row i) z).re ≤ (lin (P.row a) z).re

/-- The part of the two-scale chart conditions needed to localize a failed
mass estimate. U is the paired unimodular change, s the scaled chart.
The normalization of the two selected row differences fixes the
projected derivatives. No condition excludes additional ties. -/
structure WeightedContact (V : Set (Point n)) where
  U : Rows n n
  H : Rows n n
  right : U * H = 1
  left : H * U = 1
  slow : Set (Fin n)
  proper : slow ≠ univ
  nonempty : slow.Nonempty
  a : ℕ
  b : ℕ
  pos : 0 < a
  gap : a < b
  s : ℂ × Vec 2 → Vec n
  O : Set (Vec 2)
  openO : IsOpen O
  box : Set (Fin 2 → ℝ)
  openBox : IsOpen box
  realInput : box.Nonempty
  inside : ∀ v ∈ box, (fun i => Complex.I * (v i : ℂ)) ∈ O
  hol : ∀ w ∈ O, AnalyticAt ℂ s (0,w)
  P : BlockEquation (pairMap U '' V) slow ∅
  Q : BlockEquation (pairMap U '' V) slowᶜ slow
  i : Fin P.m
  j : Fin P.m
  l : Fin Q.m
  r : Fin Q.m
  first : ∀ v ∈ box, Tie P i j (s (0,fun k => Complex.I * (v k : ℂ)))
  second : ∀ v ∈ box, Tie Q l r (s (0,fun k => Complex.I * (v k : ℂ)))
  inverse : ∀ w ∈ O, ∀ᶠ t in 𝓝 (0 : ℂ),
    lin (P.row i - P.row j) (s (t,w)) = w 0 ∧ lin (Q.row l - Q.row r) (s (t,w)) = w 1

open scoped Classical in
def WeightedContact.physical (h : WeightedContact V) (t : ℝ) (w : Vec 2) : Vec n :=
  addMap h.H (fun i => h.s (t,w) i / (t : ℂ)^(if i ∈ h.slow then h.a else h.b))

def WeightedContact.onBase (h : WeightedContact V) :=
  ∀ w ∈ h.O, ∀ᶠ t in 𝓝[>] (0 : ℝ), h.physical t w ∈ addClosure V

/-- This records the failure of the *quantitative* estimate on any such
chart at the terminal request, without using a general exclusion theorem. -/
def NoWeightedEstimate (V : Set (Point n)) (R : Point n → Prop) :=
  ∀ h : WeightedContact V, h.onBase →
    ¬ CountPatch V R h.physical h.O h.a h.b

def NoScaledWindow (V : Set (Point n)) (R : Point n → Prop) :=
  ∀ w : Window V R, ¬ Tendsto (fun j => ‖(w.v j).1‖) atTop atTop

/-- A strict counterexample must survive both analytic routes. -/
def StrictObstruction (V : Set (Point n)) (R : Point n → Prop) :=
  Surface V ∧ Strict V ∧ SelectorRanks V ∧ OrdinarySplit V ∧
  (∃ W, FiberModel V R W ∧ FiberSplit V W) ∧ NoWeightedEstimate V R ∧
  (BadGerm V ∨ NoScaledWindow V R)

theorem strict_obstruction (s : Surface V) (st : Strict V) (req : Request V R) (h : ¬ Served V R) :
    StrictObstruction V R := by
  have hr := selector_ranks s st
  obtain ⟨W,hw⟩ := fiber_model s hr req
  have i := initial_split hr
  refine ⟨s,st,hr,i,⟨W,hw,fiber_split i hw⟩,fun _ _ he => h (count_serves he),?_⟩
  by_cases hg : BadGerm V
  · exact Or.inl hg
  · exact Or.inr (fun w _ => hg (test_obstruction h (window_region w)))

/-- Localizes failure, including in the arbitrary non-strict case.
Each request is either the original one or a lift of a specific parent. -/
theorem analytic_obstruction (h : ¬ Target) :
    ¬CurveExistence ∨ ¬RelativeExistence ∨
      ∃ m, ∃ W : Set (Point (m+1)), ∃ R, Request W R ∧ (∃ f, Principal W R f) ∧
        ¬Served W R ∧ StrictObstruction W R ∧
        ((∃ p ∈ W, ¬ ArcAt W p) ∨ NoScaledWindow W R) := by
  obtain ⟨n,hn,W,hw,hf,b,R,req,pr,hno⟩ := failure_iff.mp h
  cases b with
  | curve e => exact Or.inl fun hc => hno (hc hn hw hf e req)
  | relative e hl hm hv hd he lo hi =>
    exact Or.inr (Or.inl (fun hr => hno (hr ⟨hw,hf,e⟩ hl hm req hv hd he lo hi)))
  | strict e hs =>
    cases n with
    | zero => omega
    | succ m =>
      have ob := strict_obstruction ⟨hw,hf,e⟩ hs req hno
      exact Or.inr (Or.inr ⟨m,W,R,req,pr,hno,ob,ob.2.2.2.2.2.2.imp no_arc id⟩)
end EAC.ResultI
end
