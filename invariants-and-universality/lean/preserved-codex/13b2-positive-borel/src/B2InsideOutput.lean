import B2InsideTruth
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

theorem bankGiven.rowDef (h : SharpActualInnerZF V I) (b : bankGiven V I p L A) (u e c a : Nat) :
    insideDef V I p (fun s => rowTruth V I L A (s u) (s e) (s c) (s a)) := by
  unfold rowTruth
  apply givenField.some b.om h
  apply insideDef.both
  · apply insideDef.someMem h
    apply givenField.edge h b.rank
  apply insideDef.exists
  apply insideDef.both
  · apply bankGiven.stageDef h b
  apply insideDef.pair h

def innerColumn (V : ZFCModel.{0}) (I : V.obj → Prop) (L : Lexicon V) (A U E c a x : V.obj) :=
  ∃ t, V.mem t E ∧ sharpAssignmentPush V a t x ∧ rowTruth V I L A U E c t

theorem bankGiven.columnDef (h : SharpActualInnerZF V I) (b : bankGiven V I p L A) (u e c a x : Nat) :
    insideDef V I p (fun s => innerColumn V I L A (s u) (s e) (s c) (s a) (s x)) := by
  unfold innerColumn
  apply insideDef.someMem h
  apply insideDef.both
  · apply bankGiven.push h b
  apply bankGiven.rowDef h b

theorem subFrame.column (h : subFrame N I L E) (b : bankGiven V I p L A)
    (ip : I p) (e : I E) (cc : V.mem c L.C) (ae : V.mem a E) (xu : V.mem x U) :
    innerColumn V I L A U E c a x ↔ columnFor N c a x := by
  constructor
  · rintro ⟨t,v,q,r⟩
    exact ⟨_,h.expand v,q,(h.truth b ip e cc v).mp r⟩
  rintro ⟨t,v,q,r⟩
  have z := h.keep ae xu v q
  exact ⟨t,z,q,(h.truth b ip e cc z).mpr r⟩

def definesColumn (V : ZFCModel.{0}) (I : V.obj → Prop) (L : Lexicon V) (A U E z : V.obj) :=
  ∃ c, V.mem c L.C ∧ ∃ a, V.mem a E ∧
    ∀ x, V.mem x z ↔ V.mem x U ∧ innerColumn V I L A U E c a x

theorem bankGiven.defines (h : SharpActualInnerZF V I) (b : bankGiven V I p L A) (u e z : Nat) :
    insideDef V I p (fun s => definesColumn V I L A (s u) (s e) (s z)) := by
  have d : insideDef V I p (fun s => ∃ c, V.mem c L.C ∧ ∃ a, V.mem a (s e) ∧
      ∀ x, I x → (V.mem x (s z) ↔ V.mem x (s u) ∧ innerColumn V I L A (s u) (s e) c a x)) := by
    apply givenField.some b.codes h
    apply insideDef.someMem h
    apply insideDef.forall
    apply insideDef.iff
    · apply insideDef.mem
    apply insideDef.both
    · apply insideDef.mem
    apply bankGiven.columnDef h b
  refine d.congr ?_
  intro s m
  constructor
  · rintro ⟨c,k,a,r,f⟩
    exact ⟨c,k,a,r,fun x =>
      ⟨fun v => (f _ (h.transitive _ _ (m z) v)).mp v,
        fun v => (f _ (h.transitive _ _ (m u) v.1)).mpr v⟩⟩
  exact fun ⟨c,k,a,r,f⟩ => ⟨c,k,a,r,fun x _ => f x⟩

end IU13B2.Dyadic.InternalTree.Loom
