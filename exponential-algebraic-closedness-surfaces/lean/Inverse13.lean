module
public import Speed13
public import Selector13
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform
variable {b : Bool} {I α : Type} {n r : ℕ} {U : Set (α → ℂ)}

open Geo

theorem freshV (b : Bool) (U : Set (α → ℂ)) (n : ℕ) :
    V b (extra U n) (fun z => Local.readV z.2) :=
  fun i => .re (.var (.inr ⟨.inl i,rfl⟩))

theorem old {t : α → ℝ} (a : T b U t) (n : ℕ) : T b (extra U n) (fun z => t z.1) :=
  a.subst_input id Prod.fst fun v hv => .var (.inl ⟨v,hv,rfl⟩)

theorem exV (P : α → Space n → Prop)
    (h : Form b (extra U n) (fun z => P z.1 (Local.readV z.2))) :
    Form b U (fun z => ∃ x, P z x) := by
  apply (Form.ex h).congr
  exact fun _ => ⟨fun ⟨_,hp⟩ => ⟨_,hp⟩,fun ⟨x,hx⟩ => ⟨(fun i => (x i:ℂ),0),hx⟩⟩

theorem clock_form {v y : α → Space n} {t : α → ℝ}
    (hv : V b U v) (ht : T b U t) (hy : V b U y) :
    T b U (fun z => clock (v z) (t z) (y z)) := by
  have he := Expr.sum Finset.univ (fun z j => (v z j:ℂ) * (y z j:ℂ))
    (fun j => (hv j).mul (hy j))
  simpa only [T,clock,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul]
    using ((ht.add he).add (c (b := b) (U := U) n)).div (c (speed n))

abbrev Slots (I : Type) (n : ℕ) := I ⊕ (Fin n ⊕ Bool)

def input (z : Slots I n → ℝ) := z ∘ Sum.inl
def weights (z : Slots I n → ℝ) : Space n := fun j => z (.inr (.inl j))
def send (x : I → ℝ) (v : Space n) (a d : ℝ) : Slots I n → ℝ :=
  Sum.elim x (Sum.elim v (fun i => if i then d else a))

variable {f : (I → ℝ) → ℝ → Space n}

def back (f : (I → ℝ) → ℝ → Space n) (z : Slots I n → ℝ) (s t : ℝ) :=
  t ∈ Ioo (z (.inr (.inr false))) (z (.inr (.inr true))) ∧
    clock (weights z) t (f (input z) t) = s

def walk (f : (I → ℝ) → ℝ → Space n) (z : Slots I n → ℝ) (s : ℝ) :=
  f (input z) (first (back f) z s)

def active (f : (I → ℝ) → ℝ → Space n) (z : Slots I n → ℝ) (s : ℝ) :=
  ∃ t, back f z s t

theorem back_form (hf : Curve b f) : Rel b (back f) := by
  intro α U z s t hz hs ht
  refine ((lt (hz (.inr (.inr false))) ht).conj (lt ht (hz (.inr (.inr true))))).conj ?_
  let P := fun i (y : Space n) => (∀ j, f (input (z i)) (t i) j = y j) ∧ clock (weights (z i)) (t i) y = s i
  have e : Form b U (fun i => ∃ y, P i y) := by
    apply exV P
    have hv := freshV b U n
    refine (Form.all _ (fun j => hf j (x := fun i => input (z i.1))
      (fun k => old (hz (.inl k)) n) (old ht n) (hv j))).conj ?_
    exact eq (clock_form (v := fun i => weights (z i.1))
      (fun j => old (hz (.inr (.inl j))) n) (old ht n) hv) (old hs n)
  apply e.congr
  intro i
  constructor
  · rintro ⟨y,he,hc⟩
    rw [funext he]
    exact hc
  exact fun h => ⟨_,fun _ => rfl,h⟩

theorem walk_form (hf : Curve b f) : Curve b (walk f) := by
  intro j α U z s y hz hs hy
  apply plug (F := first (back f)) (first_form (R := back f) (back_form hf)) hz hs
    (fun i v => f (input (z i)) v j = y i)
  exact hf j (x := fun i => input (z i.1)) (fun k => w (hz (.inl k))) (fresh b _) (w hy)

theorem at_clock {x : I → ℝ} {v : Space n} {a d t : ℝ} (h : Signed v (f x) a d)
    (ht : t ∈ Ioo a d) : walk f (send x v a d) (clock v t (f x t)) = f x t := by
  have hmin : IsLeast {z | back f (send x v a d) (clock v t (f x t)) z} t := by
    refine ⟨⟨ht,rfl⟩,?_⟩
    intro y hy
    exact le_of_eq ((forward h).injOn ht hy.1 hy.2.symm)
  unfold walk
  rw [first_least (R := back f) (x := send x v a d) (t := clock v t (f x t)) hmin]
  rfl

end EAC.ResultI.Count.HP.Uniform
end
