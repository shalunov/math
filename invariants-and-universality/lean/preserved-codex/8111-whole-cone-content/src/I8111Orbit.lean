import I8111Internal

/-! Iteration of a definable class operation on model objects through the model's own omega. No bound on its range is supplied. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Internal
universe u
variable {M : Model.{u}}
open Classical
open Reach (ordinalD succ_ord succ_mem below cmp zero_ord)
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T T₀ T₁ : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}

variable {R : M.obj → M.obj → Prop} {φ : M.obj → M.obj}
variable {δ ε : M.obj}


def FunctionD (M : Model.{u}) (φ : M.obj → M.obj) :=
  ∀ {Γ : Type u} {C : Ctx M Γ} {u : Γ → M.obj}, V C u → V C (fun i => φ (u i))

def RelationD (M : Model.{u}) (R : M.obj → M.obj → Prop) :=
  ∀ {Γ : Type u} {C : Ctx M Γ} {u v : Γ → M.obj}, V C u → V C v → D C (fun i => R (u i) (v i))

def Steps (M : Model.{u}) (φ : M.obj → M.obj) (a : M.obj) (n : N M) (g : M.obj) :=
  read M g (0 : N M).v = a ∧ ∀ i : N M, i < n → read M g (S i).v = φ (read M g i.v)

theorem stepsD (d : FunctionD M φ) (a : V C u) (l : Num C i) (b : V C v) :
    D C (fun t => Steps M φ (u t) (i t) (v t)) := by
  apply D.and ((b.rd (V.const _)).eq a)
  apply D.allN
  let j := Num.norm (V.last C)
  exact (j.lt l.up).imp ((b.up.rd j.s.v).eq (d (b.up.rd j.v)))

theorem steps_exist (d : FunctionD M φ) (a : M.obj) (n : N M) :
    ∃ g, Steps M φ a n g := by
  apply D.ind (r:=fun n => ∃ g, Steps M φ a n g) _ _ _ n
  · apply D.ex
    exact stepsD d (V.const _) (Num.norm (V.root M)).up (V.last _)
  · exact ⟨snoc M.empty 0 a,snoc_last _ _ _,fun i l => (lt0 _ l).elim⟩
  rintro i ⟨g,e,t⟩
  refine ⟨snoc g (S i) (φ (read M g i.v)),?_,?_⟩
  · rw [snoc_old _ _ (ltS.mpr (zle _)),e]
  intro j l
  rw [snoc_old _ _ l]
  rcases ltS.mp l with rfl|p
  · rw [snoc_last]
  rw [snoc_old _ _ (Sle.mp (monoS (Sle.mpr p))),t j p]

theorem Steps.matching (b : Steps M φ a n g) (c : Steps M φ a m h)
    (r : l ≤ n) (s : l ≤ m) : read M g l.v = read M h l.v := by
  suffices ∀ i : N M, i ≤ n → i ≤ m → read M g i.v = read M h i.v from this _ r s
  intro i
  apply D.ind (r:=fun j => j ≤ n → j ≤ m → read M g j.v = read M h j.v) _ _ _ i
  · let t := Num.norm (V.root M)
    exact (t.le (Num.const _)).imp ((t.le (Num.const _)).imp
      (((V.const _).rd t.v).eq ((V.const _).rd t.v)))
  · exact fun _ _ => b.1.trans c.1.symm
  intro j ih x y
  rw [b.2 _ (Sle.mp x),c.2 _ (Sle.mp y),ih (le_of_lt (Sle.mp x)) (le_of_lt (Sle.mp y))]

def iter (M : Model.{u}) (φ : M.obj → M.obj) (a : M.obj) (n : N M) :=
  pick M.empty (fun x => ∃ g, Steps M φ a n g ∧ read M g n.v = x)

theorem iterD (d : FunctionD M φ) (a : V C u) (l : Num C i) :
    V C (fun t => iter M φ (u t) (i t)) := by
  apply V.pick (r:=fun t x => ∃ g, Steps M φ (u t) (i t) g ∧ read M g (i t).v = x) (V.const _)
  apply D.ex
  exact (stepsD d a.up.up l.up.up (V.last C.up)).and
    (((V.last C.up).rd l.up.up.v).eq (V.last C).up)

theorem Steps.value (b : Steps M φ a n g) : iter M φ a n = read M g n.v := by
  apply pick_spec (p:=fun x => ∃ h, Steps M φ a n h ∧ read M h n.v = x) ⟨g,b,rfl⟩
  rintro _ ⟨h,e,rfl⟩
  exact e.matching b (refl _) (refl _)

theorem iter_zero (d : FunctionD M φ) (a : M.obj) : iter M φ a 0 = a :=
  let ⟨_,b⟩ := steps_exist d a 0
  b.value.trans b.1

theorem iter_succ (d : FunctionD M φ) (a : M.obj) (n : N M) :
    iter M φ a (S n) = φ (iter M φ a n) := by
  obtain ⟨g,b⟩ := steps_exist d a (S n)
  obtain ⟨h,r⟩ := steps_exist d a n
  rw [b.value,r.value,b.2 _ (next n),b.matching r (le_of_lt (next n)) (refl _)]

end IU8111DC.TreeGame.Challenge.Internal
