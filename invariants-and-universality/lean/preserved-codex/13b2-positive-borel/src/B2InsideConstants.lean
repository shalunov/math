import B2InsideLexicon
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

variable {A D c E n R₀ : V.obj} {N : SharpTruthFrame V U A}

variable {L : Lexicon V}

def givenField (V : ZFCModel.{0}) (I : V.obj → Prop) (p x : V.obj) :=
  I x ∧ ∀ j, insideDef V I p (fun s => s j = x)

theorem field_root (i : I p) : givenField V I p p :=
  ⟨i,fun j => ⟨.eq (j+1) 0,fun _ _ => Iff.rfl⟩⟩

theorem givenField.parts (h : SharpActualInnerZF V I)
    (d : givenField V I p (V.ordered x y)) : givenField V I p x ∧ givenField V I p y := by
  have b := h.pairFields (h.pairFields d.1).2
  constructor
  · refine ⟨b.1,?_⟩
    intro j
    have a : insideDef V I p (fun s => ∃ t, I t ∧ t = V.ordered x y ∧
        ∃ r, I r ∧ t = V.ordered (s j) r) := by
      apply insideDef.exists
      exact (d.2 0).both (insideDef.exists (R := fun s r => s 0 = V.ordered (s (j+1)) r)
        (insideDef.ordered h p 1 (j+2) 0))
    exact a.congr fun _ _ => ⟨fun ⟨_,_,e,_,_,f⟩ => (ordered_inj (M := V) (f.symm.trans e)).1,
      fun e => ⟨_,d.1,rfl,_,b.2,by rw [e]⟩⟩
  refine ⟨b.2,?_⟩
  intro j
  have a : insideDef V I p (fun s => ∃ t, I t ∧ t = V.ordered x y ∧
      ∃ r, I r ∧ t = V.ordered r (s j)) := by
    apply insideDef.exists
    exact (d.2 0).both (insideDef.exists (R := fun s r => s 0 = V.ordered r (s (j+1)))
      (insideDef.ordered h p 1 0 (j+2)))
  exact a.congr fun _ _ => ⟨fun ⟨_,_,e,_,_,f⟩ => (ordered_inj (M := V) (f.symm.trans e)).2,
    fun e => ⟨_,d.1,rfl,_,b.1,by rw [e]⟩⟩

theorem givenField.use (r : givenField V I p x)
    (d : insideDef V I p (fun s => R (fun j => s (j+1)) (s 0))) :
    insideDef V I p (fun s => R s x) := by
  have a := insideDef.exists (R := fun s t => t = x ∧ R s t) ((r.2 0).both d)
  exact a.congr fun _ _ => ⟨fun ⟨_,_,e,u⟩ => e ▸ u,fun u => ⟨_,r.1,rfl,u⟩⟩

theorem givenField.edge (h : SharpActualInnerZF V I) (r : givenField V I p x) (i j : Nat) :
    insideDef V I p (fun s => V.atPair x (s i) (s j)) :=
  r.use (R := fun s x => V.atPair x (s i) (s j)) (insideDef.pair h p 0 (i+1) (j+1))

theorem givenField.mem (r : givenField V I p x) (i : Nat) :
    insideDef V I p (fun s => V.mem (s i) x) :=
  r.use (R := fun s x => V.mem (s i) x) (insideDef.mem V I p (i+1) 0)

theorem givenField.some (r : givenField V I p x) (h : SharpActualInnerZF V I)
    (d : insideDef V I p (fun s => R (fun j => s (j+1)) (s 0))) :
    insideDef V I p (fun s => ∃ y, V.mem y x ∧ R s y) := by
  have a := insideDef.exists (R := fun s y => V.mem y x ∧ R s y) ((r.mem 0).both d)
  exact a.congr fun _ _ => ⟨fun ⟨_,_,e⟩ => ⟨_,e⟩,fun ⟨_,m,w⟩ =>
    ⟨_,h.transitive _ _ r.1 m,m,w⟩⟩

theorem givenField.all (r : givenField V I p x) (h : SharpActualInnerZF V I)
    (d : insideDef V I p (fun s => R (fun j => s (j+1)) (s 0))) :
    insideDef V I p (fun s => ∀ y, V.mem y x → R s y) := by
  have a := insideDef.forall (R := fun s y => V.mem y x → R s y) ((r.mem 0).imp d)
  exact a.congr fun _ _ => ⟨fun t _ m => t _ (h.transitive _ _ r.1 m) m,
    fun t y _ => t y⟩

end IU13B2.Dyadic.InternalTree.Loom
