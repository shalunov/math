import SharpActualEMFiniteHull
import SharpActualEMPaddedGrammar

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {H T F P C A K : V.obj}

private def emHeld (V : ZFCModel.{0}) (H F x : V.obj) : Prop :=
  V.mem x H ∧ V.app F x = x

private def emFixedByMembers (V : ZFCModel.{0}) (H F : V.obj) : Prop :=
  ∀ x, V.mem x H → (∀ y, V.mem y x → emHeld V H F y) → V.app F x = x

private theorem emFixMembers
    (tr : V.isTrans T) (fm : V.Map F H T) (fo : V.Onto F H T)
    (atomic : ∀ x y, V.mem x H → V.mem y H →
      (V.mem (V.app F x) (V.app F y) ↔ V.mem x y)) : emFixedByMembers V H F := by
  intro x xh fixed
  apply V.laws.ext
  intro z
  constructor
  · intro zx
    obtain ⟨u,uh,rfl⟩ := fo _ (tr _ (fm.2 _ xh).1 _ zx)
    have ux := (atomic _ _ uh xh).mp zx
    rwa [(fixed _ ux).2]
  · intro zx
    obtain ⟨zh,eq⟩ := fixed _ zx
    have q := (atomic _ _ zh xh).mpr zx
    rwa [eq] at q

private theorem emHeldOrdered (cl : SharpEMMountClosure V H) (fix : emFixedByMembers V H F)
    {x y : V.obj} (a : emHeld V H F x) (b : emHeld V H F y) :
    emHeld V H F (V.ordered x y) := by
  have pair {u v : V.obj} (uh : emHeld V H F u) (vh : emHeld V H F v) :
      emHeld V H F (V.pair u v) := by
    have p := cl.pair _ _ uh.1 vh.1
    refine ⟨p,fix _ p ?_⟩
    intro z zz
    rcases (V.laws.pair_spec _ _ _).mp zz with rfl|rfl
    · exact uh
    · exact vh
  exact pair (pair a a) (pair a b)

private theorem emHeldMap (cl : SharpEMMountClosure V H) (fix : emFixedByMembers V H F)
    (nat : ∀ i, V.mem i V.omega → emHeld V H F i)
    {b U f : V.obj} (bo : V.mem b V.omega) (fm : V.Map f V.omega U)
    (values : ∀ i, V.mem i V.omega → emHeld V H F (V.app f i))
    (tail : ∀ i, V.mem i V.omega → ¬ V.mem i b → V.atPair f i V.empty) :
    emHeld V H F f := by
  have fh := sharp_actual_em_hull_padded_map cl (fun i io => (nat i io).1) bo fm
    (fun i io => (values i io).1) tail
  refine ⟨fh,fix _ fh ?_⟩
  intro z zf
  obtain ⟨i,io,rfl⟩ := fm.1 _ zf
  exact emHeldOrdered cl fix (nat _ io) (values _ io)

/-- Even if every externally specified input program is absent from
the hull, all the padded representatives are present and fixed. -/
theorem sharp_actual_em_padded_codes_fixed
    (cl : SharpEMMountClosure V H) (oh : V.sub V.omega H)
    (tr : V.isTrans T) (fm : V.Map F H T) (fo : V.Onto F H T)
    (atomic : ∀ x y, V.mem x H → V.mem y H →
      (V.mem (V.app F x) (V.app F y) ↔ V.mem x y))
    (p : V.Product V.omega V.omega P) (stock : sharpEMPaddedCodes V P C) :
    ∀ c, V.mem c C → V.mem c H ∧ V.app F c = c := by
  have fix := emFixMembers tr fm fo atomic
  have same := sharp_actual_em_fixed_segment V.omega_ord.1 oh tr fm fo atomic
  have nat (i : V.obj) (io : V.mem i V.omega) : emHeld V H F i := ⟨oh _ io,same _ io⟩
  intro c cc
  obtain ⟨e,k,i,em,km,io,rfl,_,_,b,bo,small,tail⟩ := (stock _).mp cc
  have key := emHeldMap cl fix nat bo km (fun j jo => nat _ (km.2 _ jo).1) tail
  have bounds (t : V.obj) (to' : V.mem t V.omega) (z : V.obj) (zy : V.mem z (V.app e t)) :
      V.mem t (sharpTag V 8) ∧ ∃ u v, V.mem u b ∧ V.mem v b ∧ z = V.ordered u v := by
    obtain ⟨u,v,_,_,rfl⟩ := (p z).mp ((V.laws.power_spec _ _).mp (em.2 _ to').1 _ zy)
    obtain ⟨t8,ub,vb⟩ := small t u v ⟨_,(em.2 _ to').2,zy⟩
    exact ⟨t8,u,v,ub,vb,rfl⟩
  have rows (t : V.obj) (to' : V.mem t V.omega) : emHeld V H F (V.app e t) := by
    have h := sharp_actual_em_hull_square cl oh bo (Y := V.app e t)
      (fun z zy => (bounds _ to' _ zy).2)
    refine ⟨h,fix _ h ?_⟩
    intro z zy
    obtain ⟨u,v,ub,vb,rfl⟩ := (bounds _ to' _ zy).2
    exact emHeldOrdered cl fix (nat _ (V.omega_ord.1 _ bo _ ub))
      (nat _ (V.omega_ord.1 _ bo _ vb))
  have etail (t : V.obj) (to' : V.mem t V.omega) (large : ¬ V.mem t (sharpTag V 8)) :
      V.atPair e t V.empty := by
    have eq := V.laws.ext (V.app e t) V.empty fun z =>
      ⟨fun zy => (large (bounds _ to' z zy).1).elim,fun h => (V.laws.empty_spec _ h).elim⟩
    exact eq ▸ (em.2 _ to').2
  have tab := emHeldMap cl fix nat (emCompiler_sharp_tag_natural V 8) em rows etail
  exact emHeldOrdered cl fix (emHeldOrdered cl fix tab key) (nat _ io)

/-- Fixing the grammar slots does not require all old reals in H.
A code argument, an operand and either kind of edge are fixed by
their actual set presentations. -/
theorem sharp_actual_em_padded_slots_fixed
    (cl : SharpEMMountClosure V H) (oh : V.sub V.omega H)
    (tr : V.isTrans T) (fm : V.Map F H T) (fo : V.Onto F H T)
    (atomic : ∀ x y, V.mem x H → V.mem y H →
      (V.mem (V.app F x) (V.app F y) ↔ V.mem x y))
    (fa : V.app F A = A) {v : Nat → V.obj}
    (p : V.Product V.omega V.omega P) (stock : sharpEMPaddedCodes V P (v 0))
    (G : SharpEMGrammarAt V A v K) (vh : ∀ n, V.mem (v n) H) :
    ∀ n, V.app F (v n) = v n := by
  have fix := emFixMembers tr fm fo atomic
  have same := sharp_actual_em_fixed_segment V.omega_ord.1 oh tr fm fo atomic
  have nat (i : V.obj) (io : V.mem i V.omega) : emHeld V H F i := ⟨oh _ io,same _ io⟩
  have code (i : V.obj) (ic : V.mem i (v 0)) : emHeld V H F i :=
    sharp_actual_em_padded_codes_fixed cl oh tr fm fo atomic p stock i ic
  have edge {X : V.obj} {R : V.obj → V.obj → Prop} {n : Nat}
      (r : V.Rel (v 0) X (v n) R) (val : ∀ y, V.mem y X → emHeld V H F y) :
      V.app F (v n) = v n := by
    refine fix _ (vh n) ?_
    intro z zr
    obtain ⟨x,y,xc,yv,rfl⟩ := r.1 _ zr
    exact emHeldOrdered cl fix (code x xc) (val y yv)
  intro n
  rcases n with _|_|_|_|_|_|_|_|_|_|_|_|n
  · exact fix _ (vh 0) code
  · have wh := vh 1
    rw [G.omega] at wh ⊢
    exact fix _ wh nat
  · rw [G.zero]
    exact same _ V.laws.infinity.1.1
  · exact edge G.el nat
  · exact edge G.er nat
  · exact edge G.ml nat
  · exact edge G.mr nat
  · exact edge G.mk nat
  · rw [G.marked]
    exact fa
  · exact edge G.fl code
  · exact edge G.fr code
  · exact edge G.body code
  · rw [G.tail]
    exact same _ V.laws.infinity.1.1

theorem sharp_actual_em_mounted_padded
    (cl : SharpEMMountClosure V H) (oh : V.sub V.omega H)
    (tr : V.isTrans T) (fm : V.Map F H T) (fo : V.Onto F H T)
    (atomic : ∀ x y, V.mem x H → V.mem y H →
      (V.mem (V.app F x) (V.app F y) ↔ V.mem x y))
    (fa : V.app F A = A) {v : Nat → V.obj}
    (p : V.Product V.omega V.omega P) (stock : sharpEMPaddedCodes V P (v 0))
    (G : SharpEMGrammarAt V A v K) (vh : ∀ n, V.mem (v n) H) :
    sharpEMMountedGrammar V A H F v := by
  have eq : (fun n => V.app F (v n)) = v :=
    funext (sharp_actual_em_padded_slots_fixed cl oh tr fm fo atomic fa p stock G vh)
  exact ⟨vh,K,eq.symm ▸ G⟩

end IU13B2.Dyadic.InternalTree.Loom
