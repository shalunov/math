import SharpActualEMCanonicalDef

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- A single ordinary formula before the choice of ambient model. -/
def sharpEMUniform (P : ∀ V : ZFCModel.{0}, (Nat → V.obj) → Prop) : Prop :=
  ∃ p : Formula, ∀ (V : ZFCModel.{0}) (s : Nat → V.obj), p.holds V.mem s ↔ P V s

namespace sharpEMUniform
variable {P Q : ∀ V : ZFCModel.{0}, (Nat → V.obj) → Prop}

theorem atom (i j : Nat) : sharpEMUniform (fun V s => V.mem (s i) (s j)) :=
  ⟨.mem i j,fun _ _ => Iff.rfl⟩

theorem equal (i j : Nat) : sharpEMUniform (fun _ s => s i = s j) :=
  ⟨.eq i j,fun _ _ => Iff.rfl⟩

theorem imp (hp : sharpEMUniform P) (hq : sharpEMUniform Q) :
    sharpEMUniform (fun V s => P V s → Q V s) := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  exact ⟨.imp p q,fun V s => imp_congr (hp V s) (hq V s)⟩

theorem neg (hp : sharpEMUniform P) : sharpEMUniform (fun V s => ¬ P V s) :=
  hp.imp (Q := fun _ _ => False) ⟨.bot, fun _ _ => Iff.rfl⟩

theorem congr (hp : sharpEMUniform P) (h : ∀ V s, P V s ↔ Q V s) : sharpEMUniform Q := by
  obtain ⟨p,hp⟩ := hp
  exact ⟨p,fun V s => (hp V s).trans (h V s)⟩

theorem both (hp : sharpEMUniform P) (hq : sharpEMUniform Q) :
    sharpEMUniform (fun V s => P V s ∧ Q V s) := by
  apply (hp.imp hq.neg).neg.congr
  intro V s
  exact ⟨fun h => ⟨Classical.byContradiction (fun n => h fun p _ => n p),
    Classical.byContradiction (fun n => h fun _ => n)⟩,fun h k => k h.1 h.2⟩

theorem either (hp : sharpEMUniform P) (hq : sharpEMUniform Q) :
    sharpEMUniform (fun V s => P V s ∨ Q V s) := by
  apply (hp.neg.imp hq).congr
  intro V s
  exact ⟨fun h => (Classical.em (P V s)).elim Or.inl (fun n => .inr (h n)),
    fun h n => h.elim (fun p => (n p).elim) id⟩

theorem iff (hp : sharpEMUniform P) (hq : sharpEMUniform Q) :
    sharpEMUniform (fun V s => P V s ↔ Q V s) :=
  ((hp.imp hq).both (hq.imp hp)).congr fun _ _ =>
    ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem every {R : ∀ V : ZFCModel.{0}, (Nat → V.obj) → V.obj → Prop}
    (h : sharpEMUniform (fun V s => R V (fun i => s (i+1)) (s 0))) :
    sharpEMUniform (fun V s => ∀ x, R V s x) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨.all p,fun V s => forall_congr' fun x => hp V (push x s)⟩

theorem some {R : ∀ V : ZFCModel.{0}, (Nat → V.obj) → V.obj → Prop}
    (h : sharpEMUniform (fun V s => R V (fun i => s (i+1)) (s 0))) :
    sharpEMUniform (fun V s => ∃ x, R V s x) := by
  apply (every (R := fun V s x => ¬ R V s x) h.neg).neg.congr
  intro V s
  exact ⟨fun n => Classical.byContradiction fun no => n fun x hx => no ⟨x,hx⟩,
    fun ⟨x,hx⟩ n => n x hx⟩

theorem pairEq (i j k : Nat) :
    sharpEMUniform (fun V s => s i = V.pair (s j) (s k)) := by
  have d : sharpEMUniform (fun V s => ∀ z, V.mem z (s i) ↔ z = s j ∨ z = s k) := by
    apply every
    exact (atom 0 (i+1)).iff ((equal 0 (j+1)).either (equal 0 (k+1)))
  exact d.congr fun V _ => ⟨fun h => V.laws.ext _ _ fun x => (h x).trans
    (V.laws.pair_spec _ _ x).symm,fun e x => e.symm ▸ V.laws.pair_spec _ _ x⟩

theorem orderedEq (a b c : Nat) :
    sharpEMUniform (fun V s => s a = V.ordered (s b) (s c)) := by
  have h : sharpEMUniform (fun V s => ∃ u v, u = V.pair (s b) (s b) ∧
      v = V.pair (s b) (s c) ∧ s a = V.pair u v) := by
    repeat first | apply pairEq | apply both | apply some
  exact h.congr fun _ _ => ⟨fun ⟨u,v,hu,hv,e⟩ => by subst u v; exact e,
    fun e => ⟨_,_,rfl,rfl,e⟩⟩

theorem atPair (a b c : Nat) :
    sharpEMUniform (fun V s => V.atPair (s a) (s b) (s c)) := by
  have h : sharpEMUniform (fun V s => ∃ z, z = V.ordered (s b) (s c) ∧ V.mem z (s a)) := by
    apply some
    exact (orderedEq 0 (b+1) (c+1)).both (atom 0 (a+1))
  exact h.congr fun _ _ => ⟨fun ⟨z,e,hz⟩ => by subst z; exact hz,fun ht => ⟨_,rfl,ht⟩⟩

theorem sub (a b : Nat) : sharpEMUniform (fun V s => V.sub (s a) (s b)) := by
  unfold Sets.sub
  apply every
  exact (atom 0 (a+1)).imp (atom 0 (b+1))

macro "emUniformD" : tactic => `(tactic|
  repeat first | apply sharpEMUniform.atom | apply sharpEMUniform.equal
               | apply sharpEMUniform.atPair | apply sharpEMUniform.orderedEq
               | apply sharpEMUniform.sub | apply sharpEMUniform.pairEq
               | apply sharpEMUniform.both | apply sharpEMUniform.either
               | apply sharpEMUniform.iff | apply sharpEMUniform.neg
               | apply sharpEMUniform.imp | apply sharpEMUniform.some | apply sharpEMUniform.every)

-- Graph and successor arguments of InternalMaps16410 with one common formula.
theorem graph (f a b : Nat) :
    sharpEMUniform (fun V s => V.Map (s f) (s a) (s b)) := by
  have h : sharpEMUniform (fun V s =>
      (∀ t, V.mem t (s f) → ∃ x y, V.mem x (s a) ∧ V.mem y (s b) ∧ t = V.ordered x y) ∧
      ∀ x, V.mem x (s a) → ∃ y, V.mem y (s b) ∧ V.atPair (s f) x y ∧
        ∀ z, V.mem z (s b) → V.atPair (s f) x z → z = y) := by emUniformD
  apply h.congr
  intro V s
  constructor
  · intro g
    exact (Rel.map (P := V.atPair (s f)) ⟨g.1,fun _ _ _ _ => Iff.rfl⟩ g.2).1
  · intro g
    constructor
    · intro t ht
      obtain ⟨x,hx,e⟩ := g.1 t ht
      exact ⟨x,_,hx,(g.2 _ hx).1,e⟩
    · intro x hx
      exact ⟨_,(g.2 _ hx).1,(g.2 _ hx).2,fun _ _ hz => (map_at g hz).symm⟩

theorem injection (f a b : Nat) :
    sharpEMUniform (fun V s => V.Map (s f) (s a) (s b) ∧ V.InjOn (s f) (s a)) := by
  have h : sharpEMUniform (fun V s => V.Map (s f) (s a) (s b) ∧ ∀ x y z,
      V.atPair (s f) x z → V.atPair (s f) y z → x = y) := by
    apply both
    · apply graph
    · emUniformD
  apply h.congr
  intro V s
  apply and_congr_right
  intro hf
  constructor
  · intro j x y hx hy e
    exact j _ _ _ (hf.2 _ hx).2 (e.symm ▸ (hf.2 _ hy).2)
  · intro i x y z hx hy
    exact i _ _ (pair_domain hf hx).1 (pair_domain hf hy).1
      ((map_at hf hx).trans (map_at hf hy).symm)

theorem succEq (a b : Nat) : sharpEMUniform (fun V s => s a = V.succ (s b)) := by
  have h : sharpEMUniform (fun V s => ∀ x, V.mem x (s a) ↔ V.mem x (s b) ∨ x = s b) := by emUniformD
  apply h.congr
  intro V s
  constructor
  · exact fun h => V.laws.ext _ _ fun x => (h x).trans (V.mem_succ _ _).symm
  · intro e x
    rw [e,V.mem_succ]


end sharpEMUniform
end IU13B2.Dyadic.InternalTree.Loom
