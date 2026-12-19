module
public import Tower8
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Local

variable {n : ℕ} {α : Type} {U : Set (α → ℂ)}

abbrev Slots (n : ℕ) := Coord n × Bool × Bool
def width (n : ℕ) := Fintype.card (Slots n)
def slot (n : ℕ) : Slots n ≃ Fin (width n) := Fintype.equivFin _

/-- A rational surjection from an open square to the full real line. -/
def realAt (v : Space (width n)) (i : Coord n) (b : Bool) :=
  (v (slot n (i,b,false)) - 1/2) / v (slot n (i,b,true))

def cAt (v : Space (width n)) (i : Coord n) : ℂ :=
  (realAt v i false : ℂ) + (realAt v i true : ℂ) * Complex.I

def decode (n : ℕ) (v : Space (width n)) : Point n :=
  (fun i => cAt v (.inl i),fun i => cAt v (.inr i))

theorem coord_decode (v : Space (width n)) (i : Coord n) :
    coords (decode n v) i = cAt v i := by cases i <;> rfl

theorem real_square (r : ℝ) : ∃ v : Bool → ℝ, (∀ b, v b ∈ Ioo (0:ℝ) 1) ∧
    (v false - 1/2)/v true = r := by
  let t := 1/(4*(1+|r|))
  have ht : 0 < t := by unfold t; positivity
  have h : 4*(1+|r|)*t = 1 := by unfold t; field_simp
  refine ⟨fun b => if b then t else 1/2+r*t,?_,?_⟩
  · have h₁ := mul_le_mul_of_nonneg_right (le_abs_self r) ht.le
    have h₂ := mul_le_mul_of_nonneg_right (neg_le_abs r) ht.le
    intro b; cases b <;> simp only [Bool.false_eq_true,↓reduceIte,mem_Ioo] <;>
      constructor <;> nlinarith [mul_nonneg (abs_nonneg r) ht.le]
  simp only [Bool.false_eq_true,↓reduceIte]
  exact (div_eq_iff ht.ne').mpr (by ring)

theorem decode_onto (p : Point n) : ∃ v, cube v ∧ decode n v = p := by
  let a (i : Coord n) (b : Bool) := if b then (coords p i).im else (coords p i).re
  choose g hg he using fun i b => real_square (a i b)
  let v := fun j => g ((slot n).symm j).1 ((slot n).symm j).2.1 ((slot n).symm j).2.2
  have hv (i b) : realAt v i b = a i b := by
    simpa only [realAt,v,Equiv.symm_apply_apply] using he i b
  have hc (i) : cAt v i = coords p i := by
    simp only [cAt,hv,a,Bool.false_eq_true,↓reduceIte,Complex.re_add_im]
  exact ⟨v,fun j => hg _ _ _,Prod.ext (funext fun i => hc (.inl i)) (funext fun i => hc (.inr i))⟩

theorem decoded_expr {x : α → Space (width n)} (hx : Tuple U x) (i : Coord n) :
    Expr true U (fun a => coords (decode n (x a)) i) := by
  have hr (b : Bool) : Term U (fun a => realAt (x a) i b) := by
    simp only [Term,realAt,Complex.ofReal_div]
    exact (sub (hx _) (lit (1/2))).div (hx _)
  simp only [coord_decode,cAt]
  exact (hr false).add ((hr true).mul (.const _))

theorem decode_cont (n : ℕ) : ContinuousOn (decode n) {v | cube v} := by
  have hr (i : Coord n) (b : Bool) :
      ContinuousOn (fun v => realAt v i b) {v | cube v} :=
    ((continuous_apply _).continuousOn.sub continuousOn_const).div
      (continuous_apply _).continuousOn (fun v hv => (hv _).1.ne')
  have hc (i : Coord n) : ContinuousOn (fun v => cAt v i) {v | cube v} :=
    (Complex.continuous_ofReal.comp_continuousOn (hr i false)).add
      ((Complex.continuous_ofReal.comp_continuousOn (hr i true)).mul continuousOn_const)
  exact (continuousOn_pi.mpr (fun i => hc (.inl i))).prodMk
    (continuousOn_pi.mpr (fun i => hc (.inr i)))

end EAC.ResultI.Count.HP.Local
end
