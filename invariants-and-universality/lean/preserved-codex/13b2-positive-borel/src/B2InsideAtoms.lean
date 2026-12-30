import B2InsideDef
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

variable {I : V.obj → Prop} {p U W F Z G i j : V.obj}
variable {P Q : (Nat → V.obj) → Prop} {R : (Nat → V.obj) → V.obj → Prop}

theorem insideDef.mem (V : ZFCModel.{0}) (I : V.obj → Prop) (p : V.obj) (i j : Nat) :
    insideDef V I p (fun s => V.mem (s i) (s j)) :=
  ⟨.mem (i+1) (j+1),fun _ _ => Iff.rfl⟩

theorem insideDef.eq (V : ZFCModel.{0}) (I : V.obj → Prop) (p : V.obj) (i j : Nat) :
    insideDef V I p (fun s => s i = s j) := ⟨.eq (i+1) (j+1),fun _ _ => Iff.rfl⟩

theorem insideDef.pair (h : SharpActualInnerZF V I) (p : V.obj) (i j k : Nat) :
    insideDef V I p (fun s => V.atPair (s i) (s j) (s k)) := by
  refine ⟨sharpRename Nat.succ (sharpBAtPair i j k).compile,fun s a => ?_⟩
  exact (sharp_class_rename _ _ _ _ _).trans
    (((sharpBAtPair i j k).absolute I h.transitive s a).trans (sharp_bat_pair_sat _ _ _ _))

theorem insideDef.ordered (h : SharpActualInnerZF V I) (p : V.obj) (i j k : Nat) :
    insideDef V I p (fun s => s i = V.ordered (s j) (s k)) := by
  refine ⟨sharpRename Nat.succ (sharpBOrdered i j k).compile,fun s a => ?_⟩
  exact (sharp_class_rename _ _ _ _ _).trans
    (((sharpBOrdered i j k).absolute I h.transitive s a).trans (sharp_bordered_sat _ _ _ _))

theorem insideDef.congr (a : insideDef V I p P)
    (e : ∀ s, (∀ i, I (s i)) → (P s ↔ Q s)) : insideDef V I p Q := by
  obtain ⟨d,h⟩ := a
  exact ⟨d,fun s t => (h s t).trans (e s t)⟩

theorem insideDef.allMem (h : SharpActualInnerZF V I) (j : Nat)
    (d : insideDef V I p (fun s => R (fun i => s (i+1)) (s 0))) :
    insideDef V I p (fun s => ∀ x, V.mem x (s j) → R s x) := by
  have a := insideDef.forall (R := fun s x => V.mem x (s j) → R s x)
    ((insideDef.mem V I p 0 (j+1)).imp d)
  exact a.congr fun s t => ⟨fun b x m => b x (h.transitive _ _ (t _) m) m,fun b x _ => b x⟩

theorem insideDef.someMem (h : SharpActualInnerZF V I) (j : Nat)
    (d : insideDef V I p (fun s => R (fun i => s (i+1)) (s 0))) :
    insideDef V I p (fun s => ∃ x, V.mem x (s j) ∧ R s x) := by
  have a := insideDef.exists (R := fun s x => V.mem x (s j) ∧ R s x)
    ((insideDef.mem V I p 0 (j+1)).both d)
  exact a.congr fun s t => ⟨fun ⟨x,_,w⟩ => ⟨x,w⟩,fun ⟨x,m,r⟩ =>
    ⟨x,h.transitive _ _ (t _) m,m,r⟩⟩

theorem insideDef.succ (h : SharpActualInnerZF V I) (p : V.obj) (i j : Nat) :
    insideDef V I p (fun s => s i = V.succ (s j)) := by
  have a := insideDef.forall (R := fun s x => V.mem x (s i) ↔ V.mem x (s j) ∨ x = s j)
    ((insideDef.mem V I p 0 (i+1)).iff
      ((insideDef.mem V I p 0 (j+1)).either (insideDef.eq V I p 0 (j+1))))
  refine a.congr ?_
  intro s m
  constructor
  · intro b
    apply V.laws.ext
    intro x
    rw [V.mem_succ]
    constructor
    · exact fun r => (b x (h.transitive _ _ (m i) r)).mp r
    rintro (r|rfl)
    · exact (b x (h.transitive _ _ (m j) r)).mpr (.inl r)
    exact (b _ (m j)).mpr (.inr rfl)
  intro e x _
  rw [e,V.mem_succ]

end IU13B2.Dyadic.InternalTree.Loom
