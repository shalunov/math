import DARow

/-! At depth one there is one turn and residue zero. Every physical
block starts with exactly one fresh marker, followed by old singletons. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne
open Spacer Replacement Feldman Finset
open scoped Classical

open Decoration Rule
variable {N C L : ℕ}

theorem paired_cat {A : Type} (f : Fin (N*C) → List A) :
    (cat fun d : Fin N => cat fun i : Fin C => f (finProdFinEquiv (d,i))) = cat f := by
  have he (d : Fin N) (i : Fin C) :
      finProdFinEquiv (d,i) = (⟨d.val*C+i.val, by
        have := Nat.mul_le_mul_right C d.isLt
        rw [Nat.succ_mul] at this
        omega⟩ : Fin (N*C)) := by
    apply Fin.ext
    rw [finProdFinEquiv_apply_val]
    dsimp
    rw [Nat.mul_comm, Nat.add_comm]
  unfold cat
  rw [List.ofFn_mul f, List.flatten_flatten, List.map_ofFn]
  simp only [Function.comp_def, he]

theorem one_cat {A : Type} (f : Fin 1 → List A) : cat f = f 0 := by
  simp [cat, List.ofFn_succ]

def chunk (l : ℕ) (x : Letter) := beginMark :: List.replicate (l-1) x

theorem chunk_length (hl : 0 < L) (x : Letter) : (chunk L x).length = L := by
  rw [chunk, List.length_cons, List.length_replicate]; omega

theorem chunk_at (f : Fin N → Letter) (hl : 0 < L) (p : ℕ) (hp : p < N*L)
    (hn : p % L ≠ 0) :
    (cat (fun i => chunk L (f i)))[p]? = some (f ⟨p/L, (Nat.div_lt_iff_lt_mul hl).mpr hp⟩) := by
  let X : Bank (Fin N) Letter L := ⟨fun i => chunk L (f i), fun i => chunk_length hl _⟩
  let xs := List.ofFn (fun i : Fin N => i)
  have hh : xs.length = N := List.length_ofFn
  let i : Fin xs.length := ⟨p/L, ((Nat.div_lt_iff_lt_mul hl).mpr hp).trans_eq hh.symm⟩
  have hx : X.run xs = cat (fun j => chunk L (f j)) := by
    unfold Bank.run xs
    rw [List.map_ofFn]
    rfl
  have hh' := X.one xs i
  rw [hx] at hh'
  have get : xs.get i = ⟨p/L, (Nat.div_lt_iff_lt_mul hl).mpr hp⟩ := by
    unfold xs; rw [List.get_ofFn]; rfl
  rw [get] at hh'
  let v := f ⟨p/L, (Nat.div_lt_iff_lt_mul hl).mpr hp⟩
  change crop _ (p/L*L) L = chunk L v at hh'
  have he := congrArg (fun z : List Letter => z[p%L]?) hh'
  have hm := Nat.mod_lt p hl
  have hd : p/L*L + p%L = p := by rw [Nat.mul_comm, Nat.div_add_mod]
  dsimp only [crop] at he
  rw [List.getElem?_take_of_lt hm, List.getElem?_drop, hd] at he
  refine he.trans ?_
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [hr, chunk, List.getElem?_cons_succ, List.getElem?_replicate_of_lt (by omega)]

variable (e : Tolerances) (w : Word Bits 1) (j : Row e 1)

def symbol (i : Position e 0) : Letter := Sum.inl (old e 0 w j i)

theorem first_block (m d : ℕ) (i : Position e 0) :
    block 0 (angle e 0) (ell e 0) m d (Spacer.inputs e 0 w j i) =
    chunk (ell e 0) (symbol e w j i) := by
  have hr : residue 0 (angle e 0) m d = 0 := by
    unfold residue; rw [show (angle e 0).q = 1 from rfl, Nat.mod_one]
  have hi : Spacer.inputs e 0 w j i = [symbol e w j i] := by
    unfold Spacer.inputs; rw [Rule.name]; rfl
  rw [block, hr, hi, show (angle e 0).q = 1 from rfl]
  simp only [Nat.sub_zero, List.replicate_one, repeatWord, List.flatten_replicate_singleton,
    List.replicate_zero, List.append_nil]
  rfl

theorem cat0 (f : Fin (angle e 0).q → List Letter) :
    cat f = f ⟨0,(angle e 0).pos⟩ := one_cat f

theorem literal :
    name e true 1 w j = cat (fun i => chunk (ell e 0) (symbol e w j i)) := by
  rw [stage_twist e 0, twist]
  rw [cat0 e]
  simp only [first_block]
  exact paired_cat (fun i => chunk (ell e 0) (symbol e w j i))
end ToralAbC.Symbolic.DepthOne
