import SharpMarkedForceAtomicSyntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {B : V.obj}

def sharpForceStep (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => n+k

def sharpForceUnderAll : Nat → Nat
  | 0 => 0 | 1 => 4 | 2 => 5 | 3 => 2 | n+4 => n+6

def sharpForceSyntax : Formula → Formula
  | .eq i j => sharpRename (sharpPruneForwardSlots 0 (i+3) (j+3) 1 2 0 0 0) sharpFAtomicEq
  | .mem i j => sharpRename (sharpPruneForwardSlots 0 (i+3) (j+3) 1 2 0 0 0) sharpFAtomicMem
  | .bot => .bot
  | .imp f g =>
    .all (.imp (sharpBAtPair 3 0 1).compile
      (.imp (sharpRename (sharpForceStep 2) (sharpForceSyntax f))
        (sharpFEx (sharpFAnd (sharpBAtPair 4 0 1).compile
          (sharpRename (sharpForceStep 3) (sharpForceSyntax g))))))
  | .all f => .all (.all (.imp (sharpBAtPair 4 0 2).compile
      (sharpFEx (sharpFAnd (sharpBAtPair 5 0 1).compile
        (sharpRename sharpForceUnderAll (sharpForceSyntax f))))))

def sharpForceFrame (M : Presentation O) (p : V.obj) (s : Nat → V.obj) : Nat → V.obj :=
  push p (push M.carrier (push M.edges s))

theorem sharpMarkedFrame_in (M : Presentation O) {p : V.obj} {s : Nat → V.obj}
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (pv : O.valid p) (sc : ∀ n, sharpLiteralConstructible V B (s n)) :
    ∀ n, sharpLiteralConstructible V B (sharpForceFrame M p s n) := by
  intro n
  rcases n with _|_|_|n
  · exact sharp_literal_constructible_transitive V B _ _ pc ((M.valid p).mpr pv)
  · exact pc
  · exact lc
  · exact sc n

theorem sharp_sat_force_compile (M : Presentation O)
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (f : Formula) (s : Nat → V.obj) (sc : ∀ n, sharpLiteralConstructible V B (s n))
    (p : V.obj) (pv : O.valid p) :
    sharpSat V B (sharpForceFrame M p s) (sharpForceSyntax f) ↔ sharpMarkedForces O B s f p := by
  induction f generalizing s p with
  | eq i j =>
    exact (sharp_class_rename _ _ _ _ _).trans
      (sharp_sat_atomic_eq M _ (fun n => sharpMarkedFrame_in M pc lc pv sc _) rfl rfl pv)
  | mem i j =>
    exact (sharp_class_rename _ _ _ _ _).trans
      (sharp_sat_atomic_mem M _ (fun n => sharpMarkedFrame_in M pc lc pv sc _) rfl rfl pv)
  | bot => rfl
  | imp f j hf hj =>
    let frame := sharpForceFrame M p s
    have fc := sharpMarkedFrame_in M pc lc pv sc
    have tr := sharp_literal_constructible_transitive V B
    have rd (q : V.obj) (qc : sharpLiteralConstructible V B q) :
        sharpSat V B (push q frame) (sharpBAtPair 3 0 1).compile ↔ IU11121.Forcing.Refines O q p :=
      (sharp_sat_bounded _ _ (fun n => by cases n with | zero => exact qc | succ n => exact fc n)).trans
        ((sharp_bat_pair_sat _ _ _ _).trans (M.edge q p))
    have qread (q : V.obj) (qv : O.valid q) :
        sharpSat V B (push q frame) (sharpRename (sharpForceStep 2) (sharpForceSyntax f)) ↔
          sharpMarkedForces O B s f q := by
      have e : push q frame ∘ sharpForceStep 2 = sharpForceFrame M q s := by
        funext n; cases n <;> rfl
      exact (sharp_class_rename _ _ _ _ _).trans (e.symm ▸ hf s sc q qv)
    have rread (q r : V.obj) (rv : O.valid r) :
        sharpSat V B (push r (push q frame)) (sharpRename (sharpForceStep 3) (sharpForceSyntax j)) ↔
          sharpMarkedForces O B s j r := by
      have e : push r (push q frame) ∘ sharpForceStep 3 = sharpForceFrame M r s := by
        funext n; cases n <;> rfl
      exact (sharp_class_rename _ _ _ _ _).trans (e.symm ▸ hj s sc r rv)
    have ef (q r : V.obj) (qc : sharpLiteralConstructible V B q)
        (rc : sharpLiteralConstructible V B r) :
        sharpSat V B (push r (push q frame)) (sharpBAtPair 4 0 1).compile ↔ IU11121.Forcing.Refines O r q :=
      (sharp_sat_bounded _ _ (fun n => by rcases n with _|_|n; exact rc; exact qc; exact fc n)).trans
        ((sharp_bat_pair_sat _ _ _ _).trans (M.edge r q))
    change (∀ q, sharpLiteralConstructible V B q →
      sharpSat V B (push q frame) (sharpBAtPair 3 0 1).compile →
      sharpSat V B (push q frame) (sharpRename (sharpForceStep 2) (sharpForceSyntax f)) →
      sharpSat V B (push q frame) (sharpFEx (sharpFAnd _ _))) ↔ _
    simp only [sharp_sat_exist,sharp_sat_and]
    constructor
    · intro h q qp fq
      have qc := tr _ _ pc ((M.valid q).mpr qp.1)
      obtain ⟨r,rc,e,jr⟩ := h q qc ((rd q qc).mpr qp) ((qread q qp.1).mpr fq)
      have rq := (ef q r qc rc).mp e
      exact ⟨r,rq,(rread q r rq.1).mp jr⟩
    · intro h q qc qp fq
      have rq := (rd q qc).mp qp
      obtain ⟨r,rr,jr⟩ := h q rq ((qread q rq.1).mp fq)
      have rc := tr _ _ pc ((M.valid r).mpr rr.1)
      exact ⟨r,rc,(ef q r qc rc).mpr rr,(rread q r rr.1).mpr jr⟩
  | all f hf =>
    let frame := sharpForceFrame M p s
    have fc := sharpMarkedFrame_in M pc lc pv sc
    have tr := sharp_literal_constructible_transitive V B
    have rd (x q : V.obj) (xc : sharpLiteralConstructible V B x) (qc : sharpLiteralConstructible V B q) :
        sharpSat V B (push q (push x frame)) (sharpBAtPair 4 0 2).compile ↔ IU11121.Forcing.Refines O q p :=
      (sharp_sat_bounded _ _ (fun n => by rcases n with _|_|n; exact qc; exact xc; exact fc n)).trans
        ((sharp_bat_pair_sat _ _ _ _).trans (M.edge q p))
    have rread (x q r : V.obj) (xc : sharpLiteralConstructible V B x) (rv : O.valid r) :
        sharpSat V B (push r (push q (push x frame))) (sharpRename sharpForceUnderAll (sharpForceSyntax f)) ↔
          sharpMarkedForces O B (push x s) f r := by
      have e : push r (push q (push x frame)) ∘ sharpForceUnderAll = sharpForceFrame M r (push x s) := by
        funext n; rcases n with _|_|_|_|n <;> rfl
      exact (sharp_class_rename _ _ _ _ _).trans
        (e.symm ▸ hf _ (fun n => by cases n with | zero => exact xc | succ n => exact sc n) r rv)
    have ef (x q r : V.obj) (xc : sharpLiteralConstructible V B x)
        (qc : sharpLiteralConstructible V B q) (rc : sharpLiteralConstructible V B r) :
        sharpSat V B (push r (push q (push x frame))) (sharpBAtPair 5 0 1).compile ↔
          IU11121.Forcing.Refines O r q :=
      (sharp_sat_bounded _ _ (fun n => by rcases n with _|_|_|n; exact rc; exact qc; exact xc; exact fc n)).trans
        ((sharp_bat_pair_sat _ _ _ _).trans (M.edge r q))
    change (∀ x, sharpLiteralConstructible V B x → ∀ q, sharpLiteralConstructible V B q →
      sharpSat V B (push q (push x frame)) (sharpBAtPair 4 0 2).compile →
      sharpSat V B (push q (push x frame)) (sharpFEx (sharpFAnd _ _))) ↔ _
    simp only [sharp_sat_exist,sharp_sat_and]
    constructor
    · intro h x xc q qp
      have qc := tr _ _ pc ((M.valid q).mpr qp.1)
      obtain ⟨r,rc,e,fr⟩ := h x xc q qc ((rd x q xc qc).mpr qp)
      have rq := (ef x q r xc qc rc).mp e
      exact ⟨r,rq,(rread x q r xc rq.1).mp fr⟩
    · intro h x xc q qc qp
      obtain ⟨r,rq,fr⟩ := h x xc q ((rd x q xc qc).mp qp)
      have rc := tr _ _ pc ((M.valid r).mpr rq.1)
      exact ⟨r,rc,(ef x q r xc qc rc).mpr rq,(rread x q r xc rq.1).mpr fr⟩

end IU13B2.Dyadic.InternalTree.Loom
