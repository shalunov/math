import RR.ModelMeshAnswer
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Energy
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Radius Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {P Q : N M → Prop} {a b c d x y z w k n h t : N M} {f g : Fn M}
variable {C U : N M → N M → Prop} {m j₀ l r : N M}

def atom (w k : N M) :=
  if numerator w k ≤ pow (lo w) then numerator w k else 0

def floors (w k n b : N M) :=
  stretch b (lo w) ≤ stretch (atom w k) n ∧
    ¬ stretch (S b) (lo w) ≤ stretch (atom w k) n

def leftEnd (w k n : N M) := minim (floors w k n)

theorem atomD (v : Num A i) (u : Num A j) :
    Num A (fun a => atom (i a) (j a)) := by
  have c := Num.cond (u.lt v.lo) (v.look u) (Num.const 0)
  exact Num.cond (c.le (stretchD (Num.const _) v.lo)) c (Num.const _)

theorem atom_bound (w k : N M) : atom w k ≤ pow (lo w) := by
  unfold atom
  split
  · assumption
  exact zle _

theorem leftD {k : Γ → N M} (x : Num A i) (y : Num A j) (v : Num A k) :
    Num A (fun z => leftEnd (i z) (j z) (k z)) := by
  let t := Num.norm (V.last A)
  have b := (stretchD (atomD x y) v).up
  exact minD (P:=fun z => floors (i z) (j z) (k z))
    (((stretchD t x.lo.up).le b).and ((stretchD t.s x.lo.up).le b).neg)

theorem floor_spec (w k n : N M) : floors w k n (leftEnd w k n) := by
  let P := fun b => stretch b (lo w) ≤ stretch (atom w k) n
  have d : LocalPred M P := fun b => (stretchD b (Num.const _)).le (Num.const _)
  have e : P 0 := by unfold P; rw [zero_stretch]; exact zle _
  have l : Bounded P := ⟨S (stretch (atom w k) n),fun _ t => ltS.mpr (ll (grows _ _) t)⟩
  obtain ⟨b,a,g⟩ := max_index d e l
  exact (min_spec (P:=floors w k n) (fun u => (d u).and (d u.s).neg) ⟨b,a,g⟩).1

def rational (w : N M) : Fn M := fun z =>
  let b := leftEnd w (lo z) (hi z)
  if hi z = lo w then cp (atom w (lo z)) (atom w (lo z)) else cp b (S b)

theorem rationalD (v : Num A i) : FnV A (fun z => rational (i z)) := by
  let t := Num.norm (V.last A)
  have a := atomD v.up t.lo
  have b := leftD v.up t.lo t.hi
  exact Num.cond (t.hi.eq v.lo.up) (a.cp a) (b.cp b.s)

theorem rational_span (w k n : N M) :
    stretch (lo (rational w (cp k n))) (lo w) ≤ stretch (atom w k) n ∧
    stretch (atom w k) n ≤ stretch (hi (rational w (cp k n))) (lo w) := by
  by_cases e : n = lo w
  · simp only [rational,lo_cp,hi_cp,e,ite_true]
    exact ⟨refl _,refl _⟩
  simp only [rational,lo_cp,hi_cp,e,ite_false]
  have h := floor_spec w k n
  exact ⟨h.1,.inr ((total _ _).resolve_left h.2)⟩

theorem rational_cube (w : N M) : Cube (rational w) := by
  intro i n
  apply cancel_stretch (n:=lo w)
  rw [scaled_pow]
  exact ll (rational_span w i n).1 (stretch_mono n (atom_bound _ _))

theorem rational_brackets (w : N M) : Brackets (rational w) := by
  refine ⟨graph_exists ((rationalD (Num.const w)).call (Num.norm (V.root M))),?_,?_⟩
  · intro i n
    by_cases e : n = lo w
    · simp only [rational,lo_cp,hi_cp,e,ite_true]
      exact .inr (next _)
    simp only [rational,lo_cp,hi_cp,e,ite_false]
    exact refl _
  intro i n m
  apply cancel_stretch (n:=lo w)
  rw [stretch_swap,stretch_swap _ n]
  apply ll (stretch_mono _ (rational_span w i n).1)
  rw [stretch_swap]
  exact stretch_mono _ (rational_span w i m).2

end RR.Internal.Energy
