import SharpMarkedFiniteLex
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

inductive SharpBoundedFormula where
  | eq (i j : Nat)
  | mem (i j : Nat)
  | bot
  | imp (p q : SharpBoundedFormula)
  | allMem (i : Nat) (p : SharpBoundedFormula)

def SharpBoundedFormula.compile : SharpBoundedFormula → Formula
  | .eq i j => .eq i j
  | .mem i j => .mem i j
  | .bot => .bot
  | .imp p q => .imp p.compile q.compile
  | .allMem i p => .all (.imp (.mem 0 (i+1)) p.compile)

def SharpBoundedFormula.sat (V : ZFCModel.{0}) (s : Nat → V.obj) : SharpBoundedFormula → Prop
  | .eq i j => s i = s j
  | .mem i j => V.mem (s i) (s j)
  | .bot => False
  | .imp p q => p.sat V s → q.sat V s
  | .allMem i p => ∀ x, V.mem x (s i) → p.sat V (push x s)

theorem SharpBoundedFormula.absolute (f : SharpBoundedFormula) (C : V.obj → Prop)
    (tr : ∀ x y, C x → V.mem y x → C y)
    (s : Nat → V.obj) (ins : ∀ n, C (s n)) :
    sharpClassSat V.mem C s f.compile ↔ f.sat V s := by
  induction f generalizing s with
  | eq i j => rfl
  | mem i j => rfl
  | bot => rfl
  | imp p q hp hq => exact imp_congr (hp _ ins) (hq _ ins)
  | allMem i p hp =>
    have p' (x : V.obj) (xc : C x) :
        sharpClassSat V.mem C (push x s) p.compile ↔ p.sat V (push x s) :=
      hp _ (fun n => by cases n with | zero => exact xc | succ n => exact ins n)
    constructor
    · intro h x xi
      have xc := tr _ _ (ins i) xi
      exact (p' x xc).mp (h x xc xi)
    · intro h x xc xi
      exact (p' x xc).mpr (h x xi)

def SharpBoundedFormula.and (p q : SharpBoundedFormula) : SharpBoundedFormula :=
  .imp (.imp p (.imp q .bot)) .bot

def SharpBoundedFormula.or (p q : SharpBoundedFormula) : SharpBoundedFormula :=
  .imp (.imp p .bot) q

def SharpBoundedFormula.not (p : SharpBoundedFormula) : SharpBoundedFormula := .imp p .bot

def SharpBoundedFormula.someMem (i : Nat) (p : SharpBoundedFormula) : SharpBoundedFormula :=
  SharpBoundedFormula.not (SharpBoundedFormula.allMem i p.not)

theorem SharpBoundedFormula.sat_and (s : Nat → V.obj) (p q : SharpBoundedFormula) :
    (p.and q).sat V s ↔ p.sat V s ∧ q.sat V s := by
  classical
  simp [SharpBoundedFormula.and,SharpBoundedFormula.sat]

theorem SharpBoundedFormula.sat_or (s : Nat → V.obj) (p q : SharpBoundedFormula) :
    (p.or q).sat V s ↔ p.sat V s ∨ q.sat V s := by
  classical
  constructor
  · intro h
    by_cases p' : p.sat V s
    · exact .inl p'
    · exact .inr (h p')
  · exact fun h no => h.elim (fun yes => (no yes).elim) id

theorem SharpBoundedFormula.sat_someMem (s : Nat → V.obj) (i : Nat) (p : SharpBoundedFormula) :
    (SharpBoundedFormula.someMem i p).sat V s ↔ ∃ z, V.mem z (s i) ∧ p.sat V (push z s) := by
  classical
  change (¬ ∀ z, V.mem z (s i) → ¬ p.sat V (push z s)) ↔ _
  exact ⟨fun h => Classical.byContradiction (fun no => h (fun z zi hp => no ⟨z,zi,hp⟩)),
    fun ⟨z,zi,hp⟩ no => no z zi hp⟩

def sharpBPair (z a b : Nat) : SharpBoundedFormula :=
  (SharpBoundedFormula.mem a z).and ((SharpBoundedFormula.mem b z).and (.allMem z ((SharpBoundedFormula.eq 0 (a+1)).or (.eq 0 (b+1)))))

theorem sharp_bpair_sat (s : Nat → V.obj) (z a b : Nat) :
    (sharpBPair z a b).sat V s ↔ s z = V.pair (s a) (s b) := by
  unfold sharpBPair
  rw [SharpBoundedFormula.sat_and,SharpBoundedFormula.sat_and]
  change (V.mem (s a) (s z) ∧ V.mem (s b) (s z) ∧ ∀ x, V.mem x (s z) →
    (SharpBoundedFormula.or (.eq 0 (a+1)) (.eq 0 (b+1))).sat V (push x s)) ↔ _
  constructor
  · rintro ⟨az,bz,h⟩
    apply V.laws.ext
    intro x
    rw [V.laws.pair_spec]
    exact ⟨fun hx => (SharpBoundedFormula.sat_or _ _ _).mp (h x hx),
      fun e => e.elim (fun eq => eq.symm ▸ az) (fun eq => eq.symm ▸ bz)⟩
  · intro h
    refine ⟨h.symm ▸ (V.laws.pair_spec _ _ _).mpr (.inl rfl),
      h.symm ▸ (V.laws.pair_spec _ _ _).mpr (.inr rfl),fun x hx => ?_⟩
    exact (SharpBoundedFormula.sat_or _ _ _).mpr ((V.laws.pair_spec _ _ _).mp (h ▸ hx))

def sharpBOrdered (z a b : Nat) : SharpBoundedFormula :=
  .someMem z (.someMem (z+1) ((sharpBPair 1 (a+2) (a+2)).and
    ((sharpBPair 0 (a+2) (b+2)).and (sharpBPair (z+2) 1 0))))

theorem sharp_bordered_sat (s : Nat → V.obj) (z a b : Nat) :
    (sharpBOrdered z a b).sat V s ↔ s z = V.ordered (s a) (s b) := by
  unfold sharpBOrdered
  rw [SharpBoundedFormula.sat_someMem]
  constructor
  · rintro ⟨p,_,hp⟩
    obtain ⟨q,_,hq⟩ := (SharpBoundedFormula.sat_someMem _ _ _).mp hp
    rw [SharpBoundedFormula.sat_and,SharpBoundedFormula.sat_and,
      sharp_bpair_sat,sharp_bpair_sat,sharp_bpair_sat] at hq
    change p = V.singleton (s a) ∧ q = V.pair (s a) (s b) ∧ s z = V.pair p q at hq
    obtain ⟨rfl,rfl,h⟩ := hq
    exact h
  · intro eq
    have pa : V.mem (V.singleton (s a)) (V.ordered (s a) (s b)) := (V.laws.pair_spec _ _ _).mpr (.inl rfl)
    have qa : V.mem (V.pair (s a) (s b)) (V.ordered (s a) (s b)) := (V.laws.pair_spec _ _ _).mpr (.inr rfl)
    refine ⟨V.singleton (s a),eq.symm ▸ pa,(SharpBoundedFormula.sat_someMem _ _ _).mpr
      ⟨V.pair (s a) (s b),(show V.mem (V.pair (s a) (s b)) (s z) from eq.symm ▸ qa),?_⟩⟩
    rw [SharpBoundedFormula.sat_and,SharpBoundedFormula.sat_and,
      sharp_bpair_sat,sharp_bpair_sat,sharp_bpair_sat]
    exact ⟨rfl,rfl,eq⟩

def sharpBAtPair (F a b : Nat) : SharpBoundedFormula :=
  .someMem F (sharpBOrdered 0 (a+1) (b+1))

theorem sharp_bat_pair_sat (s : Nat → V.obj) (F a b : Nat) :
    (sharpBAtPair F a b).sat V s ↔ V.atPair (s F) (s a) (s b) := by
  unfold sharpBAtPair
  rw [SharpBoundedFormula.sat_someMem]
  constructor
  · rintro ⟨z,zF,zq⟩
    have eq := (sharp_bordered_sat _ _ _ _).mp zq
    change z = V.ordered (s a) (s b) at eq
    change V.mem (V.ordered (s a) (s b)) (s F)
    exact eq ▸ zF
  · intro h
    exact ⟨_,h,(sharp_bordered_sat _ _ _ _).mpr rfl⟩
end IU13B2.Dyadic.InternalTree.Loom
