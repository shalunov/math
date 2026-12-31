import Directed.UniformRadix
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

variable {h₀ p₀ a₀ b₀ c₀ : N M}

open RR.Internal.Cubical
open FirstJump.Scalar.Internal (NonDyadic random_nondyadic rankPC)

open IU8114.Finite RR.Internal.Representation
variable {p₁ q₁ l₁ : Fn M} {e₁ e₂ e₃ : N M}

variable {I : Type u} {t₀ : I → Real M} {u₁ v₁ w₁ z₁ : I → Fn M}
variable {Y₀ X₀ : I → Real M}

variable {P₁ Q₁ : I → N M → Prop}

theorem switch_local (g : Arithmetic M) (B : Real M) (a : Inside r₀) (b : Inside x₀)
    (k : N M) : switch g.project B k (past r₀ x₀ k) =
      if hi k = 0 then
        if hi (row k) ≤ 1 then
          if bit (seedOf g B r₀ x₀).tuple (lo (lo (row k))) = hi (row k) then 1 else 0
        else 0
      else 0 := by
  rw [switch,answer_ask g.projectPC a b B (ll (lo_le (row k)) (row_le k)),
    ask,ite_eq_left (lo_le _)]
  rfl

theorem SI.joinLeft (h : SI t₀ (fun x => bit (join (X₀ x) (Y₀ x)))) :
    SI t₀ (fun x => bit (X₀ x)) :=
  (h.ap (SI.idn.add SI.idn)).congr fun x i => (join_spec (X₀ x) (Y₀ x) i).1

theorem SI.joinRight (h : SI t₀ (fun x => bit (join (X₀ x) (Y₀ x)))) :
    SI t₀ (fun x => bit (Y₀ x)) :=
  (h.ap (SI.idn.add SI.idn).succ).congr fun x i => (join_spec (X₀ x) (Y₀ x) i).2

open SI in
theorem SI.outputProgram (g : Arithmetic M) (B : I → Real M) (r x : I → Fn M)
    (a : ∀ i, Inside (r i)) (b : ∀ i, Inside (x i)) :
    SI (fun i => (seedOf g (B i) (r i) (x i)).tuple)
      (fun i => bit (output g (B i) (r i) (x i))) := by
  let A := fun i => (seedOf g (B i) (r i) (x i)).tuple
  have y : SI A (fun i => bit (join (B i) (join (name g.project (r i)) (name g.project (x i))))) :=
    input A
  have u := fromName g.projectPC a y.joinRight.joinLeft
  have v := fromName g.projectPC b y.joinRight.joinRight
  let h := idn (t₀:=A)
  let t := h.left.left
  have q := (input A).ap t.left.left
  have c := h.right.ifz ((t.right.le (num 1)).choose
    ((q.eq t.right).choose (num 1) (num 0)) (num 0)) (num 0)
  have d : SI A (fun i => translate g (B i) (r i) (x i)) := by
    apply ((stable g.mulPC).ap (h.pair (c.pair (u.pair v)))).congr
    intro i k
    change _ = route _ _ _ (cp k (cp (past (r i) (x i) k) _))
    rw [route_at,switch_local g _ (a i) (b i)]
    rfl
  exact d.toName g.projectPC

theorem fixed_mult (g : Arithmetic M) :
    ∃ e, ∀ B r x, Inside r → Inside x →
      Implements (seedOf g B r x).tuple e (bit (output g B r x)) := by
  let Ω := Real M × {s : Fn M // Inside s} × {s : Fn M // Inside s}
  obtain ⟨e,u⟩ := (SI.outputProgram g (fun z : Ω => z.1)
    (fun z => z.2.1.val) (fun z => z.2.2.val)
    (fun z => z.2.1.property) (fun z => z.2.2.property)).2
  exact ⟨e,fun B r x a b => u (B,⟨r,a⟩,⟨x,b⟩)⟩

end Product

end Directed
