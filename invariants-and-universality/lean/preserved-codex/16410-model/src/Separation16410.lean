import FixedCardinalConsistency

/-! Elementary internal constructions in the published membership language.
No closure under arbitrary external predicates is used. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410
universe u

namespace ZFCModel
variable (M : ZFCModel.{u})

def D (P : (Nat → M.obj) → Prop) : Prop :=
  ∃ p : Formula, ∀ s, p.holds M.mem s ↔ P s

namespace D
variable {M} {P Q : (Nat → M.obj) → Prop}
theorem atom (M : ZFCModel.{u}) (i j : Nat) :
    M.D (fun s => M.mem (s i) (s j)) := ⟨.mem i j, fun _ => Iff.rfl⟩
theorem equal (M : ZFCModel.{u}) (i j : Nat) :
    M.D (fun s => s i = s j) := ⟨.eq i j, fun _ => Iff.rfl⟩
theorem imp (hp : M.D P) (hq : M.D Q) : M.D (fun s => P s → Q s) := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  exact ⟨.imp p q, fun s => imp_congr (hp s) (hq s)⟩
theorem neg (hp : M.D P) : M.D (fun s => ¬ P s) :=
  hp.imp (Q := fun _ => False) ⟨.bot, fun _ => Iff.rfl⟩
theorem congr (hp : M.D P) (he : ∀ s, P s ↔ Q s) : M.D Q := by
  obtain ⟨p,hp⟩ := hp
  exact ⟨p, fun s => (hp s).trans (he s)⟩
theorem both (hp : M.D P) (hq : M.D Q) : M.D (fun s => P s ∧ Q s) := by
  apply (hp.imp hq.neg).neg.congr
  intro s
  exact ⟨fun h => ⟨Classical.byContradiction (fun n => h fun p _ => n p),
    Classical.byContradiction (fun n => h fun _ => n)⟩, fun h k => k h.1 h.2⟩
theorem either (hp : M.D P) (hq : M.D Q) : M.D (fun s => P s ∨ Q s) := by
  apply (hp.neg.imp hq).congr
  intro s
  exact ⟨fun h => (Classical.em (P s)).elim Or.inl (fun n => .inr (h n)),
    fun h n => h.elim (fun p => (n p).elim) id⟩
theorem iff (hp : M.D P) (hq : M.D Q) : M.D (fun s => P s ↔ Q s) :=
  ((hp.imp hq).both (hq.imp hp)).congr fun _ => ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.mp,h.mpr⟩⟩
theorem every {R : (Nat → M.obj) → M.obj → Prop}
    (h : M.D (fun s => R (fun i => s (i+1)) (s 0))) :
    M.D (fun s => ∀ x, R s x) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨.all p, fun s => forall_congr' fun x => hp (push x s)⟩
theorem some {R : (Nat → M.obj) → M.obj → Prop}
    (h : M.D (fun s => R (fun i => s (i+1)) (s 0))) :
    M.D (fun s => ∃ x, R s x) := by
  apply (every (R := fun s x => ¬R s x) h.neg).neg.congr
  intro s
  exact ⟨fun n => Classical.byContradiction fun no => n fun x hx => no ⟨x,hx⟩,
    fun ⟨x,hx⟩ n => n x hx⟩
theorem pairEq (M : ZFCModel.{u}) (a b c : Nat) :
    M.D (fun s => s a = M.pair (s b) (s c)) := by
  apply (every (M := M) (R := fun s z => M.mem z (s a) ↔ z = s b ∨ z = s c)
    ((atom M 0 (a+1)).iff ((equal M 0 (b+1)).either (equal M 0 (c+1))))).congr
  intro s
  exact ⟨fun h => M.laws.ext _ _ fun x => (h x).trans (M.laws.pair_spec _ _ _).symm,
    fun e x => e.symm ▸ M.laws.pair_spec _ _ x⟩
end D

macro "fo16410" : tactic => `(tactic|
  repeat first | apply D.atom | apply D.equal | apply D.pairEq | apply D.both
               | apply D.either | apply D.iff | apply D.neg | apply D.imp
               | apply D.some | apply D.every)

theorem D.orderedEq (a b c : Nat) :
    M.D (fun s => s a = M.ordered (s b) (s c)) := by
  have h : M.D (fun s => ∃ u v, u = M.pair (s b) (s b) ∧
      v = M.pair (s b) (s c) ∧ s a = M.pair u v) := by fo16410
  apply h.congr
  intro s
  exact ⟨fun ⟨u,v,hu,hv,e⟩ => by subst u v; exact e, fun e => ⟨_,_,rfl,rfl,e⟩⟩

theorem D.atPair (a b c : Nat) :
    M.D (fun s => M.atPair (s a) (s b) (s c)) := by
  have h : M.D (fun s => ∃ z, z = M.ordered (s b) (s c) ∧ M.mem z (s a)) := by
    apply D.some
    exact (D.orderedEq M 0 (b+1) (c+1)).both (D.atom M 0 (a+1))
  apply h.congr
  intro s
  exact ⟨fun ⟨z,e,hz⟩ => by subst z; exact hz, fun ht => ⟨_,rfl,ht⟩⟩

theorem D.sub (a b : Nat) : M.D (fun s => M.sub (s a) (s b)) :=
  D.every (M := M) (R := fun s x => M.mem x (s a) → M.mem x (s b))
    ((D.atom M 0 (a+1)).imp (D.atom M 0 (b+1)))

macro "int16410" : tactic => `(tactic|
  repeat first | apply D.atom | apply D.equal | apply D.atPair | apply D.orderedEq
               | apply D.sub | apply D.pairEq | apply D.both | apply D.either
               | apply D.iff | apply D.neg | apply D.imp | apply D.some | apply D.every)

def env (a : M.obj) : Nat → M.obj := fun _ => a

theorem cut (A : M.obj) (s : Nat → M.obj) (P : (Nat → M.obj) → Prop) (h : M.D P) :
    ∃ B, ∀ x, M.mem x B ↔ M.mem x A ∧ P (push x s) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨B,hB⟩ := M.laws.separation p s A
  exact ⟨B,fun x => (hB x).trans (and_congr_right fun _ => hp _)⟩

/-- A relation on A × B. The free variables in P are x, y, and then the parameters. -/
def Rel (A B r : M.obj) (P : M.obj → M.obj → Prop) : Prop :=
  (∀ t, M.mem t r → ∃ x y, M.mem x A ∧ M.mem y B ∧ t = M.ordered x y) ∧
  ∀ x y, M.mem x A → M.mem y B → (M.atPair r x y ↔ P x y)

private def container (A B : M.obj) := M.power (M.power (M.sUnion (M.pair A B)))

private theorem inside {A B x y : M.obj} (hx : M.mem x A) (hy : M.mem y B) :
    M.mem (M.ordered x y) (M.container A B) := by
  have l : M.mem x (M.sUnion (M.pair A B)) :=
    (M.laws.union_spec _ _).mpr ⟨A, (M.laws.pair_spec _ _ _).mpr (.inl rfl), hx⟩
  have r : M.mem y (M.sUnion (M.pair A B)) :=
    (M.laws.union_spec _ _).mpr ⟨B, (M.laws.pair_spec _ _ _).mpr (.inr rfl), hy⟩
  apply (M.laws.power_spec _ _).mpr
  intro u hu
  apply (M.laws.power_spec _ _).mpr
  intro v hv
  rcases (M.laws.pair_spec _ _ _).mp hu with e|e <;> rw [e] at hv <;>
    rcases (M.laws.pair_spec _ _ _).mp hv with e'|e' <;> rw [e'] <;> assumption

theorem relate (A B : M.obj) (s : Nat → M.obj) (P : (Nat → M.obj) → Prop)
    (h : M.D (fun u => P (push (u 0) (push (u 1) (fun i => u (i+5)))))) :
    ∃ r, M.Rel A B r (fun x y => P (push x (push y s))) := by
  have hd : M.D (fun u => ∃ y x, M.mem x (u 1) ∧ M.mem y (u 2) ∧
      u 0 = M.ordered x y ∧ P (push x (push y (fun i => u (i+3))))) := by
    apply D.some
    apply D.some
    exact (D.atom M 0 3).both ((D.atom M 1 4).both ((D.orderedEq M 2 0 1).both h))
  obtain ⟨r,hr⟩ := M.cut (M.container A B) (push A (push B s)) _ hd
  refine ⟨r, ?_, ?_⟩
  · intro t ht
    obtain ⟨_,y,x,hx,hy,e,_⟩ := (hr t).mp ht
    exact ⟨x,y,hx,hy,e⟩
  · intro x y hx hy
    constructor
    · intro ht
      obtain ⟨_,v,u,_,_,e,hp⟩ := (hr _).mp ht
      obtain ⟨ex,ey⟩ := ordered_inj (M := M) e
      subst u v
      exact hp
    · intro hp
      exact (hr _).mpr ⟨M.inside hx hy,y,x,hx,hy,rfl,hp⟩

theorem cartesian (A B : M.obj) : ∃ C, M.Product A B C := by
  obtain ⟨r,h,h'⟩ := M.relate A B (M.env A) (fun u => u 0 = u 0) (by int16410)
  refine ⟨r,fun t => ⟨h t,?_⟩⟩
  rintro ⟨x,y,hx,hy,e⟩
  rw [e]
  exact (h' x y hx hy).mpr rfl

variable {M} {A B r : M.obj} {P : M.obj → M.obj → Prop}

theorem Rel.map (hr : M.Rel A B r P)
    (h : ∀ x, M.mem x A → ∃ y, M.mem y B ∧ P x y ∧ ∀ z, M.mem z B → P x z → z = y) :
    M.Map r A B ∧ ∀ x, M.mem x A → P x (M.app r x) := by
  have get (x) (hx : M.mem x A) :
      M.mem (M.app r x) B ∧ M.atPair r x (M.app r x) ∧ P x (M.app r x) ∧
        ∀ z, M.atPair r x z → z = M.app r x := by
    obtain ⟨y,hy,hp,uniq⟩ := h x hx
    have hit := (hr.2 _ _ hx hy).mpr hp
    have eq (z) (hz : M.atPair r x z) : z = y := by
      obtain ⟨u,v,_,hv,e⟩ := hr.1 _ hz
      obtain ⟨eu,ev⟩ := ordered_inj (M := M) e
      subst u v
      exact uniq z hv ((hr.2 _ _ hx hv).mp hz)
    rw [M.laws.application _ _ _ hit eq]
    exact ⟨hy,hit,hp,eq⟩
  refine ⟨⟨?_,fun x hx => ⟨(get x hx).1,(get x hx).2.1⟩⟩,fun x hx => (get x hx).2.2.1⟩
  intro t ht
  obtain ⟨x,y,hx,_,rfl⟩ := hr.1 t ht
  exact ⟨x,hx,congrArg (M.ordered x) ((get x hx).2.2.2 y ht)⟩

theorem map_at {x y : M.obj} (hr : M.Map r A B) (h : M.atPair r x y) :
    M.app r x = y := by
  obtain ⟨a,_,e⟩ := hr.1 _ h
  obtain ⟨ha,he⟩ := ordered_inj (M := M) e
  subst a
  exact he.symm

end ZFCModel
end IU16410
