import SharpMarkedNewDefSemantics
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop} {U A : V.obj}

def sharpNewDefParameters (J : SharpTruthFrame V U A) (W : V.obj) : Nat → V.obj :=
  fun i => match i with
  | 0 => W | 1 => U | 2 => J.C | 3 => V.omega | 4 => V.empty | 5 => J.EL
  | 6 => J.ER | 7 => J.ML | 8 => J.MR | 9 => J.Mk | 10 => A
  | 11 => J.Fl | 12 => J.Fr | 13 => J.Bdy | _ => V.empty

/-- Every syntactic test uses only the fixed literal parameters and the two bound stocks. -/
def sharpNewFrameCandidate (J : SharpTruthFrame V U A) (S E W : V.obj) : Nat → V.obj :=
  push S (push E (sharpNewDefParameters J W))

theorem sharp_new_frame_candidate (J : SharpTruthFrame V U A) (S W : V.obj) :
    sharpNewFrameCandidate J S J.E W = sharpNewFrameParams J S W := by
  funext n
  -- Both environments may use different defaults on unused slots.
  rcases n with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|n <;> rfl

theorem sharp_fnew_def_on_actual_frame (Z : SharpActualInnerZF V I)
    (J : SharpTruthFrame V U A) (root : SharpFrameRootSyntax J) (W : V.obj)
    (ec : I J.E) (sc : I J.S) (ok : ∀ k, I (sharpNewDefParameters J W k))
    (full : ∀ a, V.mem a J.E ↔ I a ∧ V.Map a V.omega U) :
    sharpClassSat V.mem I (sharpNewDefParameters J W) sharpFNewDef ↔
      ∀ x, V.mem x W ↔ I x ∧
        ∃ c a, V.mem c J.C ∧ V.mem a J.E ∧ sharpFrameDefines J c a x := by
  let s := sharpNewDefParameters J W
  unfold sharpFNewDef
  simp only [sharp_sat_exist_class,sharp_sat_and_class]
  have tc (E S : V.obj) (e : I E) (v : I S) (k : Nat) : I (sharpNewFrameCandidate J S E W k) := by
    rcases k with _|_|k
    · exact v
    · exact e
    · exact ok k
  constructor
  · rintro ⟨E,ei,S,si,hstock,hsupport,hequations,hrows⟩
    let t := sharpNewFrameCandidate J S E W
    have stock := (sharp_bnew_stock_sat Z t (tc E S ei si)).mp hstock
    have he : E = J.E := V.laws.ext _ _ fun a => by
      rw [full]
      exact ⟨fun h => by
        have ai := Z.transitive _ _ ei h
        exact ⟨ai,(stock a ai).mp h⟩,
        fun ⟨ai,m⟩ => (stock a ai).mpr m⟩
    subst E
    have ht : t = sharpNewFrameParams J S W := sharp_new_frame_candidate J S W
    have su := (sharp_bnew_support_on_frame J S W).mp (ht ▸
      (sharpBNewSupport.absolute I Z.transitive t (tc J.E S ei si)).mp hsupport)
    have eqns := (sharp_bnew_equations_on_frame J S W).mp (ht ▸
      (sharpBNewEquations.absolute I Z.transitive t (tc J.E S ei si)).mp hequations)
    have hs := sharp_frame_direct_unique J root su eqns
    subst S
    exact (sharp_fnew_rows_on_frame Z J W (ht ▸ tc J.E J.S ei si)).mp (ht ▸ hrows)
  · intro rows
    let t := sharpNewFrameCandidate J J.S J.E W
    have ht : t = sharpNewFrameParams J J.S W := sharp_new_frame_candidate J J.S W
    have ac := tc J.E J.S ec sc
    refine ⟨J.E,ec,J.S,sc, (sharp_bnew_stock_sat Z t ac).mpr ?_,
      (sharpBNewSupport.absolute I Z.transitive t ac).mpr ?_,
      (sharpBNewEquations.absolute I Z.transitive t ac).mpr ?_,
      ?_⟩
    · intro a ha
      exact (full a).trans ⟨And.right,fun h => ⟨ha,h⟩⟩
    · exact ht.symm ▸ (sharp_bnew_support_on_frame J J.S W).mpr (fun x h => ((J.truth x).mp h).1)
    · apply ht.symm ▸ (sharp_bnew_equations_on_frame J J.S W).mpr
      intro c a cc ae
      exact (J.truth _).trans ⟨
        fun h => (sharp_frame_direct_equation J root cc ae).mp h.2,
        fun h => ⟨(J.nodes _).mpr ⟨c,a,cc,ae,rfl⟩,(sharp_frame_direct_equation J root cc ae).mpr h⟩⟩
    · change sharpClassSat V.mem I t sharpFNewRows
      rw [ht]
      exact (sharp_fnew_rows_on_frame Z J W (ht ▸ ac)).mpr rows

end IU13B2.Dyadic.InternalTree.Loom
