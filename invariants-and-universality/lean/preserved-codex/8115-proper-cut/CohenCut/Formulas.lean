import CohenCut.Intersection
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenCut
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
open CohenInternal
open RR.Internal.Listing.Lottery.Shift
variable {a₀ b₀ u₀ p₀ : N M} {α β γ δ ε ζ η : Fn M}
open CohenAssembly
open Listing
variable {U₀ : Real M} {X Y : Real M → N M → Real M} {P₀ Q₀ : Real M → N M → Prop}
variable {α β γ δ : Fn M}

/-- Finite jump truth at any fixed internal depth. The sequence is a single
model object, so the depth need not be a standard numeral. -/
def levelTruth (Y r : Real M) (d i : N M) :=
  ∃ H : M.obj, entry M H 0 = join Y r ∧
    (∀ j, j < d → entry M H (S j) = jump (entry M H j)) ∧
    bit (entry M H d) i = 1

/-- Arithmetic formulas in Y and the variable tape. One number slot
encodes the free number variables. Every number quantifier ranges over
M's naturals. A level atom permits every fixed internally finite jump. -/
inductive Arith (Y : Real M) : (Real M → N M → Prop) → Prop
  | test {p : N M → Prop} (h : Check (Null M) p) : Arith Y (fun _ i => p i)
  | tape : Arith Y (fun r i => bit r i = 1)
  | oracle {x : Real M} (h : TLe x Y) : Arith Y (fun _ i => bit x i = 1)
  | level (d : N M) : Arith Y (fun r i => levelTruth Y r d i)
  | neg {P : Real M → N M → Prop} (h : Arith Y P) : Arith Y (fun r i => ¬P r i)
  | both {P Q : Real M → N M → Prop} (h : Arith Y P) (g : Arith Y Q) :
    Arith Y (fun r i => P r i ∧ Q r i)
  | pre {P : Real M → N M → Prop} {f : Fn M} (h : Arith Y P) (u : Computes (Null M) f) :
    Arith Y (fun r i => P r (f i))
  | exN {P : Real M → N M → N M → Prop} (h : Arith Y (fun r i => P r (lo i) (hi i))) :
    Arith Y (fun r i => ∃ j, P r i j)

theorem Arith.congr (h : Arith U₀ P₀) (e : ∀ r i, P₀ r i ↔ Q₀ r i) : Arith U₀ Q₀ :=
  (show P₀ = Q₀ from funext fun r => funext fun i => propext (e r i)) ▸ h

theorem Arith.imp (h : Arith U₀ P₀) (g : Arith U₀ Q₀) :
    Arith U₀ (fun r i => P₀ r i → Q₀ r i) :=
  (h.both g.neg).neg.congr (fun _ _ => by simp)

theorem Arith.iff (h : Arith U₀ P₀) (g : Arith U₀ Q₀) :
    Arith U₀ (fun r i => P₀ r i ↔ Q₀ r i) :=
  ((h.imp g).both (g.imp h)).congr (fun _ _ => iff_iff_implies_and_implies.symm)

theorem Arith.either (h : Arith U₀ P₀) (g : Arith U₀ Q₀) :
    Arith U₀ (fun r i => P₀ r i ∨ Q₀ r i) :=
  (h.neg.both g.neg).neg.congr (fun r i => by by_cases h : P₀ r i <;> simp [h])

theorem Arith.allN {F : Real M → N M → N M → Prop}
    (h : Arith U₀ (fun r i => F r (lo i) (hi i))) :
    Arith U₀ (fun r i => ∀ j, F r i j) :=
  (Arith.exN (P:=fun r i j => ¬F r i j) h.neg).neg.congr (fun _ _ => by simp)

/-- Bit graphs of tapes under number parameters. -/
def Letters (U : Real M) (X : Real M → N M → Real M) :=
  ∀ ⦃a b⦄, Computes (Null M) a → Computes (Null M) b →
    Arith U (fun r i => bit (X r (a i)) (b i) = 1)

theorem Letters.fixed (u : TLe x U₀) : Letters U₀ (fun _ _ => x) :=
  fun _ _ _ t => (Arith.oracle u).pre t

theorem Letters.input (Y : Real M) : Letters Y (fun r _ => r) :=
  fun _ _ _ t => Arith.tape.pre t

theorem Letters.pre (x : Letters U₀ X) (c : Computes (Null M) α) :
    Letters U₀ (fun r i => X r (α i)) := fun _ _ a b => x (c.ap a) b

theorem Letters.equal (x : Letters U₀ X) (b : Computes (Null M) β)
    (g : Computes (Null M) γ) : Arith U₀ (fun r i => bit (X r i) (β i) = γ i) := by
  have p := x ident b
  apply ((p.both (Arith.test (Check.eq (kon 1) g))).either
    (p.neg.both (Arith.test (Check.eq (kon 0) g)))).congr
  intro r i
  rcases bit_cases (X r i) (β i) with e|e <;> simp only [e,Ne.symm nz,not_false_eq_true,
    not_true_eq_false,false_and,true_and,false_or,or_false]

theorem Letters.join (x : Letters U₀ X) (y : Letters U₀ Y) :
    Letters U₀ (fun r i => IU823FO.join (X r i) (Y r i)) := by
  intro α β a b
  have e := (compDiv _).ap b
  have q := Arith.test (Y:=U₀) (Check.eq e.right (kon 0))
  apply ((q.imp (x a e.left)).both (q.neg.imp (y a e.left))).congr
  intro r i
  rcases parity (β i) with ⟨j,h|h⟩
  · simp only [h,div_even,lo_cp,hi_cp,not_true_eq_false,
      false_implies,true_implies,and_true]
    unfold ev; rw [(join_spec (X r (α i)) (Y r (α i)) j).1]
  simp only [h,div_odd,lo_cp,hi_cp,nz,not_false_eq_true,
    false_implies,true_implies,true_and]
  unfold ev; rw [(join_spec (X r (α i)) (Y r (α i)) j).2]

end CohenCut
