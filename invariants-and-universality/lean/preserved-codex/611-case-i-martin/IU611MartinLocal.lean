import IU611MartinFormula

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}

/- One uniform formula evaluates all internal ordinal definitions
in the varying relative constructible universes, including their
own internal satisfaction on the cumulative rank stages. -/

def reading (M : Sets.{u}) (u i x : M.obj) :=
  push u (push i (push x (push M.empty (push M.one
    (push M.two (push (M.succ M.two) (env M.omega)))))))

def formula := Uniform.uEvalOD 0 0 1 2 3 4 5 6 7

def LocalAt (M : Sets.{u}) [ZF M] (t u i x : M.obj) :=
  Inner M t x ∧ InL M t formula (reading M u i x)

theorem localD {t u i x : α → M.obj}
    (ht : E.V t) (hu : E.V u) (hi : E.V i) (hx : E.V x) :
    D E (fun w => LocalAt M (t w) (u w) (i w) (x w)) := by
  apply D.and (D.inner ht hx)
  apply D.eval ht
  rintro (_|_|_|_|_|_|_|l)
  · exact hu
  · exact hi
  · exact hx
  all_goals exact E.constant _

theorem localAtIff (ht : M.isTrans t) (u i x : (model ht).obj) :
    LocalAt M t ((inc ht).up u) ((inc ht).up i) ((inc ht).up x) ↔
      @EvalOD (model ht) (modelZF ht) u u i x := by
  haveI : ZF (model ht) := modelZF ht
  have e : (fun j => (inc ht).up (reading (model ht) u i x j)) =
      reading M ((inc ht).up u) ((inc ht).up i) ((inc ht).up x) := by
    funext j
    rcases j with (_|_|_|_|_|_|_|l) <;> rfl
  unfold LocalAt
  rw [and_iff_right (show Inner M t ((inc ht).up x) from x.property),← e,← upHolds ht]
  exact Uniform.uEvalODH (M:=model ht) (ρ:=reading (model ht) u i x)
    (u:=0) (a:=0) (j:=1) (x:=2) (Z:=3) (U:=4) (T:=5) (H:=6) (W:=7) rfl rfl rfl rfl rfl

variable {u : M.obj}

theorem localUnique (ht : M.isTrans t) (hu : Inner M t u) (oi : M.Ordinal i)
    (hx : LocalAt M t u i x) (hy : LocalAt M t u i y) : x = y := by
  haveI : ZF (model ht) := modelZF ht
  let k : (model ht).obj := ⟨i,innerOrdinal ht oi⟩
  have l := (localAtIff ht ⟨u,hu⟩ k ⟨x,hx.1⟩).mp hx
  have r := (localAtIff ht ⟨u,hu⟩ k ⟨y,hy.1⟩).mp hy
  exact congrArg (inc ht).up (l.functional r)

/-- The base of the relative hierarchy contains the parameter and
all representatives of the actual Turing degree, as sets. -/
def Seed (M : Sets.{u}) (u d t : M.obj) := TC M (M.pair u d) t

theorem seedD {u d t : α → M.obj} (hu : E.V u) (hd : E.V d) (ht : E.V t) :
    D E (fun w => Seed M (u w) (d w) (t w)) := by
  refine D.congr (P:=fun w => ∃ a, a = M.pair (u w) (d w) ∧ TC M a (t w)) ?_ ?_
  · repeat' first | apply D.tc | foStep
  intro w
  unfold Seed
  exact ⟨fun ⟨_,e,h⟩ => e ▸ h,fun h => ⟨_,rfl,h⟩⟩

theorem Seed.param (h : Seed M u d t) : Inner M t u :=
  (levelZero t).inner.down h.2.1 (h.2.1 _ h.1 _ ((z.pair_spec ..).mpr (.inl rfl)))

theorem Seed.degree (h : Seed M u d t) : Inner M t d :=
  (levelZero t).inner.down h.2.1 (h.2.1 _ h.1 _ ((z.pair_spec ..).mpr (.inr rfl)))

def LocalInvariant (M : Sets.{u}) [ZF M] (c r t a : M.obj) :=
  M.sub a c ∧ a ≠ M.empty ∧
  ∀ x y, M.mem x c → M.mem y c → Inner M t x → Inner M t y → M.atPair r x y →
    (M.mem x a ↔ M.mem y a)

def Test (M : Sets.{u}) [ZF M] (c r u d i a : M.obj) :=
  M.Ordinal i ∧ ∃ t, Seed M u d t ∧ LocalAt M t u i a ∧ LocalInvariant M c r t a

theorem testD {c r u d i a : α → M.obj}
    (hc : E.V c) (hr : E.V r) (hu : E.V u) (hd : E.V d) (hi : E.V i) (ha : E.V a) :
    D E (fun w => Test M (c w) (r w) (u w) (d w) (i w) (a w)) := by
  unfold Test LocalInvariant Ne
  repeat' first | apply seedD | apply localD | apply D.inner | foStep

theorem Test.unique (h : Test M c r u d i a) (g : Test M c r u d i b) : a = b := by
  obtain ⟨o,t,l,k,_⟩ := h
  obtain ⟨_,w,v,p,_⟩ := g
  obtain rfl := tcUnique l v
  exact localUnique l.2.1 l.param o k p

theorem Test.agree (h : Test M c r u d i a)
    (seed : Seed M u d t) (x' : M.mem x c) (y' : M.mem y c) (hx : Inner M t x)
    (hy : Inner M t y) (e : M.atPair r x y) : M.mem x a ↔ M.mem y a := by
  obtain ⟨_,_,s,_,_,_,w⟩ := h
  obtain rfl := tcUnique s seed
  exact w _ _ x' y' hx hy e

end IU611.Martin
