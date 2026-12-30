import B2InsideMarkedDef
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

theorem bankGiven.literal (h : SharpActualInnerZF V I) (b : bankGiven V I p L A)
    (ip : I p) (i j : Nat) :
    insideDef V I p (fun s => sharpLiteralMarkedDef V A (s i) (s j)) := by
  have d : insideDef V I p (fun s => ∃ E, I E ∧ envStock V I (s i) E ∧
      ∀ z, I z → (V.mem z (s j) ↔ definesColumn V I L A (s i) E z)) := by
    apply insideDef.exists
    apply insideDef.both
    · apply bankGiven.envDef h b
    apply insideDef.forall
    apply insideDef.iff
    · apply insideDef.mem
    apply bankGiven.defines h b
  refine d.congr ?_
  intro s m
  constructor
  · rintro ⟨E,e,t,w⟩
    obtain ⟨W,q,_⟩ := sharp_literal_marked_def_exists_unique V A (s i)
    have r := b.readOutput h ip (m i) e t q
    have eq : W = s j := by
      apply V.laws.ext
      intro x
      constructor
      · intro z
        have a := (r _).mp z
        exact (w _ (b.columnInside h ip (m i) e a)).mpr a
      intro z
      exact (r _).mpr ((w _ (h.transitive _ _ (m j) z)).mp z)
    exact eq ▸ q
  intro q
  obtain ⟨E,e,t⟩ := b.environment h ip (m i)
  exact ⟨E,e,t,fun _ _ => b.readOutput h ip (m i) e t q _⟩

theorem bankGiven.expressed (h : SharpActualInnerZF V I) (b : bankGiven V I p L A)
    (ip : I p) : stepExpressed V I p A := by
  intro i j
  have z : insideDef V I p (fun s => s j = V.singleton V.empty) := by
    have a : insideDef V I p (fun s => ∀ t, I t → (V.mem t (s j) ↔ t = V.empty)) := by
      apply insideDef.forall
      exact (insideDef.mem V I p 0 (j+1)).iff (b.zero.2 0)
    refine a.congr ?_
    intro s m
    constructor
    · intro l
      apply V.laws.ext
      intro x
      rw [Sets.singleton,V.laws.pair_spec]
      constructor
      · exact fun t => .inl ((l x (h.transitive _ _ (m j) t)).mp t)
      rintro (rfl|rfl) <;> exact (l _ h.zero).mpr rfl
    intro e x _
    rw [e,Sets.singleton,V.laws.pair_spec,or_self]
  exact ((b.zero.2 i).both z).either ((b.zero.2 i).neg.both (b.literal h ip i j))

theorem literal_inside_image (h : SharpActualInnerZF V I) (ip : I (L.pack A)) :
    ∃ d, ∀ z, insidePredicate V.mem I (L.pack A) d z ↔ sharpLiteralConstructible V A z :=
  let k := unpack_bank h ip
  insidePoint.read h ip (k.expressed h ip) (k.closed h ip)

end IU13B2.Dyadic.InternalTree.Loom
