import SharpMarkedForceCompile
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {B : V.obj} {S : Set V.obj}

def sharpFMisses (f : Formula) : Formula :=
  .all (.imp (sharpBAtPair 3 0 1).compile (sharpFNot (sharpRename (sharpForceStep 2) f)))

def sharpBadEnv : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | n+4 => n+4

def sharpFBad (f : Formula) : Formula :=
  sharpFEx (sharpRename sharpBadEnv (sharpFMisses (sharpForceSyntax f)))

def sharpFOr (f h : Formula) : Formula := .imp (sharpFNot f) h

theorem sharp_sat_or (s : Nat → V.obj) (f h : Formula) :
    sharpSat V B s (sharpFOr f h) ↔ sharpSat V B s f ∨ sharpSat V B s h := by
  change (¬ sharpSat V B s f → sharpSat V B s h) ↔ _
  classical
  exact ⟨fun g => by by_cases q : sharpSat V B s f; exact .inl q; exact .inr (g q),
    fun h g => h.elim (fun w => (g w).elim) id⟩

theorem sharp_sat_misses (M : Presentation O) {s : Nat → V.obj} {f : Formula} {F : V.obj → Prop}
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (sc : ∀ n, sharpLiteralConstructible V B (s n))
    (cor : ∀ q, O.valid q → (sharpSat V B (sharpForceFrame M q s) f ↔ F q))
    (p : V.obj) (pv : O.valid p) :
    sharpSat V B (sharpForceFrame M p s) (sharpFMisses f) ↔ Misses O F p := by
  let frame := sharpForceFrame M p s
  have fc := sharpMarkedFrame_in M pc lc pv sc
  have tr := sharp_literal_constructible_transitive V B
  have rd (q : V.obj) (qc : sharpLiteralConstructible V B q) :
      sharpSat V B (push q frame) (sharpBAtPair 3 0 1).compile ↔ IU11121.Forcing.Refines O q p :=
    (sharp_sat_bounded _ _ (fun n => by cases n with | zero => exact qc | succ n => exact fc n)).trans
      ((sharp_bat_pair_sat _ _ _ _).trans (M.edge q p))
  have qread (q : V.obj) (qv : O.valid q) :
      sharpSat V B (push q frame) (sharpRename (sharpForceStep 2) f) ↔ F q := by
    have e : push q frame ∘ sharpForceStep 2 = sharpForceFrame M q s := by funext n; cases n <;> rfl
    exact (sharp_class_rename _ _ _ _ _).trans (e.symm ▸ cor q qv)
  change (∀ q, sharpLiteralConstructible V B q →
      sharpSat V B (push q frame) (sharpBAtPair 3 0 1).compile →
      ¬ sharpSat V B (push q frame) (sharpRename (sharpForceStep 2) f)) ↔ _
  exact ⟨fun h q qp fq => by
      have qc := tr _ _ pc ((M.valid q).mpr qp.1)
      exact h q qc ((rd q qc).mpr qp) ((qread q qp.1).mpr fq),
    fun h q qc qp fq => by
      have rq := (rd q qc).mp qp
      exact h q rq ((qread q rq.1).mp fq)⟩

theorem sharp_sat_bad (M : Presentation O) (pc : sharpLiteralConstructible V B M.carrier)
    (lc : sharpLiteralConstructible V B M.edges) (s : Nat → V.obj)
    (sc : ∀ n, sharpLiteralConstructible V B (s n)) (f : Formula)
    (p : V.obj) (pv : O.valid p) :
    sharpSat V B (sharpForceFrame M p s) (sharpFBad f) ↔ sharpMarkedBad O B s f p := by
  unfold sharpFBad sharpMarkedBad
  rw [sharp_sat_exist]
  refine exists_congr fun x => and_congr_right fun xc => ?_
  have xs (n : Nat) : sharpLiteralConstructible V B (push x s n) := by
    cases n with | zero => exact xc | succ n => exact sc n
  have e : push x (sharpForceFrame M p s) ∘ sharpBadEnv = sharpForceFrame M p (push x s) := by
    funext n; rcases n with _|_|_|_|n <;> rfl
  exact (sharp_class_rename _ _ _ _ _).trans (e.symm ▸ sharp_sat_misses M pc lc xs
    (fun q qv => sharp_sat_force_compile M pc lc f (push x s) xs q qv) p pv)

theorem sharp_marked_decision_cut_of_syntax (M : Presentation O)
    {s : Nat → V.obj} {f : Formula} {F : V.obj → Prop}
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (sc : ∀ n, sharpLiteralConstructible V B (s n))
    (cor : ∀ q, O.valid q → (sharpSat V B (sharpForceFrame M q s) f ↔ F q)) :
    ∃ D, sharpLiteralConstructible V B D ∧ ∀ p, V.mem p D ↔
      V.mem p M.carrier ∧ DecidesAt O F p := by
  let fs := push M.carrier (push M.edges s)
  have fc (n : Nat) : sharpLiteralConstructible V B (fs n) := by
    rcases n with _|_|n
    · exact pc
    · exact lc
    · exact sc n
  obtain ⟨D,dc,rd⟩ := sharp_marked_separation V B M.carrier pc (sharpFOr f (sharpFMisses f)) fs
    (fun i _ => fc i)
  refine ⟨D,dc,fun p => (rd p).trans (and_congr_right fun h => ?_)⟩
  have pv := (M.valid p).mp h
  exact (sharp_sat_or _ _ _).trans (or_congr (cor p pv) (sharp_sat_misses M pc lc sc cor p pv))

theorem sharp_marked_actual_decision_cuts (M : Presentation O) (pc : sharpLiteralConstructible V B M.carrier)
    (lc : sharpLiteralConstructible V B M.edges) : sharpMarkedDecisionCuts M B := by
  intro s sc f
  exact ⟨sharp_marked_decision_cut_of_syntax M pc lc sc (fun p pv => sharp_sat_force_compile M pc lc f s sc p pv),
    sharp_marked_decision_cut_of_syntax M pc lc sc (fun p pv => sharp_sat_bad M pc lc s sc f p pv)⟩

theorem sharp_marked_actual_ordinary_truth (M : Presentation O) (g : Generic O S)
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (f : Formula) (s : Nat → V.obj) (sc : ∀ n, sharpLiteralConstructible V B (s n)) :
    sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B) (g.name ∘ s) f ↔ Seen S (sharpMarkedForces O B s f) := by
  exact sharp_marked_ordinary_truth M g pc lc (sharp_marked_actual_decision_cuts M pc lc) f s sc

end IU13B2.Dyadic.InternalTree.Loom
