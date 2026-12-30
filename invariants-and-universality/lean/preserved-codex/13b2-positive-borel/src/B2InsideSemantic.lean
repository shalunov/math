import B2InsideSyntax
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

def envStock (V : ZFCModel.{0}) (I : V.obj → Prop) (U E : V.obj) :=
  ∀ a, V.mem a E ↔ I a ∧ V.Map a V.omega U

theorem bankGiven.environment (h : SharpActualInnerZF V I) (b : bankGiven V I p L A)
    (ip : I p) (u : I U) : ∃ E, I E ∧ envStock V I U E := by
  obtain ⟨D,d,t⟩ := h.product b.om.1 u
  obtain ⟨K,k,r⟩ := h.power _ d
  obtain ⟨E,e,m⟩ := (b.maps h 0 1).cut (s := V.env U) h ip k (fun _ => u)
  refine ⟨E,e,fun a => (m a).trans ?_⟩
  constructor
  · exact fun z => ⟨((r _).mp z.1).1,z.2⟩
  rintro ⟨z,q⟩
  refine ⟨(r _).mpr ⟨z,?_⟩,q⟩
  intro i l
  obtain ⟨x,n,rfl⟩ := q.1 _ l
  exact (t _).mpr ⟨_,_,n,(q.2 _ n).1,rfl⟩

theorem bankGiven.envDef (h : SharpActualInnerZF V I) (b : bankGiven V I p L A) (u e : Nat) :
    insideDef V I p (fun s => envStock V I (s u) (s e)) := by
  have d : insideDef V I p (fun s => ∀ a, I a → (V.mem a (s e) ↔ V.Map a V.omega (s u))) := by
    apply insideDef.forall
    exact (insideDef.mem V I p 0 (e+1)).iff (b.maps h 0 (u+1))
  exact d.congr fun _ m => ⟨fun w a => ⟨fun t => ⟨h.transitive _ _ (m _) t,
    (w _ (h.transitive _ _ (m _) t)).mp t⟩,fun t => (w _ t.1).mpr t.2⟩,
    fun w a i => (w a).trans (and_iff_right i)⟩

def stepRow (L : Lexicon V) (A U E T c a : V.obj) :=
  sharpAtomic V L.el L.er L.ml L.mr L.markTag A c a ∨
  (∃ d, V.mem d L.C ∧ ∃ e, V.mem e L.C ∧ V.atPair L.l c d ∧ V.atPair L.r c e ∧
    (V.atPair T d a → V.atPair T e a)) ∨
  ((∃ d, V.mem d L.C ∧ V.atPair L.b c d) ∧
    ∀ d, V.mem d L.C → V.atPair L.b c d → ∀ x, V.mem x U →
      ∀ t, V.mem t E → sharpAssignmentPush V a t x → V.atPair T d t)

theorem bankGiven.stepDef (h : SharpActualInnerZF V I) (b : bankGiven V I p L A) (u e t c a : Nat) :
    insideDef V I p (fun s => stepRow L A (s u) (s e) (s t) (s c) (s a)) := by
  unfold stepRow
  repeat first | apply bankGiven.atomic h b | apply bankGiven.push h b | apply insideDef.either | apply insideDef.both | apply givenField.some b.codes h | apply givenField.all b.codes h | apply insideDef.allMem h | apply insideDef.imp | apply givenField.edge h b.left | apply givenField.edge h b.right | apply givenField.edge h b.body | apply insideDef.pair h

end IU13B2.Dyadic.InternalTree.Loom
