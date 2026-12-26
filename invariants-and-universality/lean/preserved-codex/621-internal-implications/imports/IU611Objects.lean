import IU611Syntax

/-! Construction of the sets, the quotient projection and graph operations. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u
variable {M : Sets.{u}} [z : ZF M]

namespace F

def tailEq (x y ω : Nat) : Formula :=
  ex (conj (.mem 0 (ω+1)) (.all (.imp (.mem 0 (ω+2)) (.imp (neg (.mem 0 1))
    (ex (conj (edge (x+3) 1 0) (edge (y+3) 1 0)))))))

def orbit (a c x ω : Nat) : Formula :=
  .all (iffP (.mem 0 (a+1)) (conj (.mem 0 (c+1)) (tailEq (x+1) 0 (ω+1))))

theorem orbitH {s : Nat → M.obj} {a c x ω : Nat}
    (hc : Cantor M (s c)) (hx : M.mem (s x) (s c)) (hw : s ω = M.omega) :
    Formula.holds M.mem s (orbit a c x ω) ↔ Orbit M (s c) (s x) (s a) := by
  simp only [orbit, tailEq, allH, iffH, memH, conjH, exH, impH, negH, edgeH, push, hw]
  apply forall_congr'
  intro y
  apply iff_congr Iff.rfl
  apply and_congr_right
  intro hy
  have h₁ := (hc _).mp hx
  have h₂ := (hc _).mp hy
  apply exists_congr
  intro n
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  apply forall_congr'
  intro _
  constructor
  · rintro ⟨_, h, k⟩
    exact (val (graph h₁) h).2.symm.trans (val (graph h₂) k).2
  intro e
  refine ⟨_, (h₁.2 i hi).2, ?_⟩
  rw [e]
  exact (h₂.2 i hi).2

end F

def env (x : M.obj) : Nat → M.obj := fun _ => x

theorem makeW (M : Sets.{u}) [Z : ZF M] : ∃ w, IsW M w := by
  obtain ⟨w, h⟩ := Z.separation (F.le 0 1) (env M.omega) (M.power M.omegaOne)
  exact ⟨w, fun x => by rw [h, Z.power_spec, F.leH]; rfl⟩

theorem joinMem {x a b : M.obj} :
    M.mem x (M.sUnion (M.pair a b)) ↔ M.mem x a ∨ M.mem x b := by
  rw [z.union_spec]
  constructor
  · rintro ⟨t, ht, hx⟩
    rcases (z.pair_spec ..).mp ht with rfl | rfl
    · exact Or.inl hx
    exact Or.inr hx
  rintro (ha | hb)
  · exact ⟨_, (z.pair_spec ..).mpr (Or.inl rfl), ha⟩
  exact ⟨_, (z.pair_spec ..).mpr (Or.inr rfl), hb⟩

def rect (M : Sets.{u}) (a b : M.obj) :=
  M.power (M.power (M.sUnion (M.pair a b)))

theorem rectMem {x y a b : M.obj} (hx : M.mem x a) (hy : M.mem y b) :
    M.mem (M.ordered x y) (rect M a b) := by
  apply (z.power_spec ..).mpr
  intro t ht
  apply (z.power_spec ..).mpr
  intro i hi
  apply joinMem.mpr
  rcases (either (x := x) (y := y) (i := i)).mp ⟨t, ht, hi⟩ with rfl | rfl
  all_goals first | exact Or.inl hx | exact Or.inr hy

theorem powerMaps (a b : M.obj) : ∃ c, ∀ f, M.mem f c ↔ M.Map f a b := by
  obtain ⟨c, hc⟩ := z.separation (F.func 0 1 2) (push a (env b)) (M.power (rect M a b))
  refine ⟨c, fun f => ?_⟩
  rw [hc, F.funcH, z.power_spec]
  change M.sub f (rect M a b) ∧ M.Map f a b ↔ M.Map f a b
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  intro t ht
  obtain ⟨x, hx, rfl⟩ := h.1 t ht
  exact rectMem hx (h.2 _ hx).1

theorem setsExist (M : Sets.{u}) [Z : ZF M] :
    ∃ c q w, Cantor M c ∧ Quotient M c q ∧ IsW M w := by
  obtain ⟨w, hw⟩ := makeW M
  obtain ⟨c, hc⟩ := powerMaps M.omega M.two
  obtain ⟨q, hq⟩ := Z.separation
    (F.ex (F.conj (.mem 0 2) (F.orbit 1 2 0 3))) (push c (env M.omega)) (M.power c)
  refine ⟨c, q, w, hc, fun a => ?_, hw⟩
  rw [hq, Z.power_spec, F.exH]
  constructor
  · rintro ⟨_, x, hx⟩
    rw [F.conjH, F.memH] at hx
    exact ⟨x, hx.1, (F.orbitH (M := M) (s := push x (push a (push c (env M.omega))))
      (a := 1) (c := 2) (x := 0) (ω := 3) hc hx.1 rfl).mp hx.2⟩
  rintro ⟨x, hx, ha⟩
  refine ⟨fun y hy => ((ha y).mp hy).1, x, ?_⟩
  rw [F.conjH, F.memH]
  exact ⟨hx, (F.orbitH (M := M) (s := push x (push a (push c (env M.omega))))
      (a := 1) (c := 2) (x := 0) (ω := 3) hc hx rfl).mpr ha⟩

/-- A relation on actual objects which has a first-order definition,
including its parameter environment. Bound variable 0 is the output. -/
def DefRel (M : Sets.{u}) (P : M.obj → M.obj → Prop) : Prop :=
  ∃ (p : Formula) (s : Nat → M.obj), ∀ x y,
    p.holds M.mem (push y (push x s)) ↔ P x y

namespace F

def liftRen (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => r i + 1

def ren (r : Nat → Nat) : Formula → Formula
  | .eq i j => .eq (r i) (r j)
  | .mem i j => .mem (r i) (r j)
  | .bot => .bot
  | .imp p q => .imp (ren r p) (ren r q)
  | .all p => .all (ren (liftRen r) p)

omit z in
theorem renH {s t : Nat → M.obj} {r : Nat → Nat} (p : Formula) (h : ∀ i, t (r i) = s i) :
    (ren r p).holds M.mem t ↔ p.holds M.mem s := by
  induction p generalizing s t r with
  | eq i j => simp [ren, h]
  | mem i j => simp [ren, h]
  | bot => rfl
  | imp p q ih jh => exact imp_congr (ih h) (jh h)
  | all p ih =>
    apply forall_congr'
    intro x
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => exact h i

end F

theorem makeGraph {a b : M.obj} {P : M.obj → M.obj → Prop} (hp : DefRel M P)
    (ht : ∀ x, M.mem x a → ∃ y, M.mem y b ∧ P x y)
    (hu : ∀ x, M.mem x a → ∀ y t, M.mem y b → M.mem t b → P x y → P x t → y = t) :
    ∃ f, M.Map f a b ∧ ∀ x, M.mem x a → P x (M.app f x) := by
  obtain ⟨p,s,hp⟩ := hp
  let r := F.liftRen (F.liftRen (fun i => i+3))
  obtain ⟨f,hf⟩ := z.separation (F.ex (F.ex (F.conj (F.op 2 1 0)
    (F.conj (.mem 1 3) (F.conj (.mem 0 4) (F.ren r p)))))) (push a (push b s)) (rect M a b)
  have spec (t) : M.mem t f ↔ ∃ x y, t = M.ordered x y ∧ M.mem x a ∧ M.mem y b ∧ P x y := by
    rw [hf]
    have h (x y) : (F.ren r p).holds M.mem (push y (push x (push t (push a (push b s))))) ↔
        P x y := by
      refine (F.renH p ?_).trans (hp x y)
      rintro (_ | _ | i)
      all_goals rfl
    simp only [F.exH, F.conjH, F.opH, F.memH, h, push]
    refine ⟨And.right, fun he => ⟨?_, he⟩⟩
    obtain ⟨x,y,rfl,hx,hy,_⟩ := he
    exact rectMem hx hy
  have output (x) (hx : M.mem x a) (y) (hy : M.mem y b) (h : P x y) : M.app f x = y := by
    apply z.application _ _ _ ((spec _).mpr ⟨x,y,rfl,hx,hy,h⟩)
    intro t h'
    obtain ⟨u,v,e,_,hv,hv'⟩ := (spec _).mp h'
    obtain ⟨rfl,rfl⟩ := orderedEq.mp e
    exact hu _ hx _ _ hv hy hv' h
  refine ⟨f, ⟨?_,?_⟩,?_⟩
  · intro t ht'
    obtain ⟨x,y,rfl,hx,hy,h⟩ := (spec _).mp ht'
    exact ⟨x,hx,congrArg (M.ordered x) (output x hx y hy h).symm⟩
  · intro x hx
    obtain ⟨y,hy,h⟩ := ht x hx
    rw [output _ hx _ hy h]
    exact ⟨hy, (spec _).mpr ⟨x,y,rfl,hx,hy,h⟩⟩
  intro x hx
  obtain ⟨y,hy,h⟩ := ht x hx
  rw [output _ hx _ hy h]
  exact h

end IU611
