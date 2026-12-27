import RealCarrier1795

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

abbrev Box := ℚ × ℚ × ℚ × ℚ × ℚ

def Test (F : ℝ → ℝ → ℝ) (a b d e r : ℚ) :=
  ∀ x y : ℝ, (a:ℝ) ≤ x → x ≤ b → (d:ℝ) ≤ y → y ≤ e → (r:ℝ) < F x y

def insideBox (F : ℝ → ℝ → ℝ) (b : Box) :=
  Test F b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2

def box (a b d e r : S.{u}) := pairSet (pairSet (pairSet a b) (pairSet d e)) r

def boxTree (x : Box) : Tree :=
  .pair (.pair (.pair (ratTree x.1) (ratTree x.2.1))
    (.pair (ratTree x.2.2.1) (ratTree x.2.2.2.1))) (ratTree x.2.2.2.2)

def Boxes (V : S.{u}) (N : Clock O) (F : ℝ → ℝ → ℝ) (R₀ : S.{u}) :=
  R₀ ∈ V ∧ ∀ x, x ∈ R₀ ↔ ∃ a b d e r : ℚ, Test F a b d e r ∧
    x.Equiv (box (rat N a) (rat N b) (rat N d) (rat N e) (rat N r))

variable {Pos : Type u} [Preorder Pos]

theorem boxesClub (e₀ : Presentation Pos B) (κ θ : Cardinal.{u}) (f : ℝ → ℝ → ℝ) :
    ∀ᶠ M in club, ∀ F : FilterOn M Pos, ∀ G : Generic M B, ∀ m : Interpretation G κ θ,
      Link e₀ F m → ∀ V : S.{u}, V.Equiv (extension F) →
        ∀ N : Clock (segment M ℵ₀), (∀ n ∈ segment M ℵ₀, Normalize.sub n (segment M ℵ₀)) →
          ∃ R₀, Boxes V N f R₀ := by
  filter_upwards [batchClub e₀ κ θ (fun i : {p : Box // insideBox f p} => boxTree i.val)]
    with M h F G m l V same N down
  obtain ⟨R₀,hr,u⟩ := h _ _ _ l _ same
  have eq (a b d e r : ℚ) : (Tree.out.{u} (boxTree (a,b,d,e,r))).Equiv
      (box (rat N a) (rat N b) (rat N d) (rat N e) (rat N r)) := by
    have t (q : ℚ) : (Tree.out.{u} (ratTree q)).Equiv (rat N q) := numeral N down _
    exact pairSet_congr (pairSet_congr (pairSet_congr (t _) (t _))
      (pairSet_congr (t _) (t _))) (t _)
  refine ⟨_,hr,fun x => ?_⟩
  rw [u]
  constructor
  · rintro ⟨⟨⟨a,b,d,e,r⟩,q⟩,v⟩
    exact ⟨a,b,d,e,r,q,v.trans (eq _ _ _ _ _)⟩
  rintro ⟨a,b,d,e,r,q,v⟩
  exact ⟨⟨(a,b,d,e,r),q⟩,v.trans (eq _ _ _ _ _).symm⟩

theorem rectangleTest {F : ℝ → ℝ → ℝ} {x y : ℝ}
    (h : ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (x,y)) {r : ℚ} (lt : (r:ℝ) < F x y) :
    ∃ a b d e : ℚ, a < x ∧ x ≤ b ∧ d < y ∧ y ≤ e ∧ Test F a b d e r := by
  obtain ⟨δ,pos,q⟩ := Metric.continuousAt_iff.mp h _ (sub_pos.mpr lt)
  obtain ⟨a,lo,ax⟩ := exists_rat_btwn (sub_lt_self x pos)
  obtain ⟨b,xb,hi⟩ := exists_rat_btwn (lt_add_of_pos_right x pos)
  obtain ⟨d,lo',dy⟩ := exists_rat_btwn (sub_lt_self y pos)
  obtain ⟨e,ye,hi'⟩ := exists_rat_btwn (lt_add_of_pos_right y pos)
  refine ⟨a,b,d,e,ax,xb.le,dy,ye.le,fun s t u v w z => ?_⟩
  have close : dist (s,t) (x,y) < δ := by
    simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt]
    constructor <;> constructor <;> linarith
  have g : dist (F s t) (F x y) < F x y - r := q close
  rw [Real.dist_eq,abs_lt] at g
  linarith

end IU1795.Ordinary.Scalar
end
