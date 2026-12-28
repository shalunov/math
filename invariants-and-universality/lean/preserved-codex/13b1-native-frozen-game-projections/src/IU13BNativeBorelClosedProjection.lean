import IU13BNativeNORTruthWitness
import IU13BNativeNORPrefix

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

namespace IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Wadge
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Rise

variable {M : ZFCModel.{0}}
variable {A I z B D L K R f x S : M.obj}

def SignedRoot (M : ZFCModel.{0}) (sign : Bool) (I b x z : M.obj) :=
  if sign then Read M I b x z else ¬Read M I b x z

private theorem signed_root_congr {b c : M.obj} {sign : Bool}
    (e : Read M I b x z ↔ Read M I c x z) :
    SignedRoot M sign I b x z ↔ SignedRoot M sign I c x z := by
  cases sign
  · exact not_congr e
  · exact e

/-- Actual countable ranked NOR circuit to closed Baire projection,
with either fixed root polarity. No external tree, path or rank is
used, and each projected real has an actual witness in the model. -/
theorem internal_nor_closed_body
    (w : Circuit M A L R f) (root : M.mem x A) (K : M.obj) (sign : Bool) :
    ∃ Y T, Baire M Y ∧ Rank.Height.closed M Y T ∧
      (∀ k, M.mem k T → ∃ a b, real M a ∧ M.mem b Y ∧ k = M.ordered a b) ∧
      ∀ a, real M a →
        ((∃ b, M.mem b Y ∧ M.atPair T a b) ↔
          (if sign then Lit M A L K a x else ¬Lit M A L K a x)) := by
  obtain ⟨I,z,B,D,book⟩ := codebook_exists w.1
  obtain ⟨Y,byr⟩ := M.map_space M.omega M.omega
  have rootD : ∀ i b x z : Nat, M.D (fun s => SignedRoot M sign (s i) (s b) (s x) (s z)) := by
    intro i b x z
    cases sign <;> simp only [SignedRoot, Bool.false_eq_true, ↓reduceIte] <;>
      unfold Read <;> int16410
  obtain ⟨T,r⟩ := M.relate (M.power M.omega) Y
    (push A (push L (push K (push I (push z (push B (push D (M.env x))))))))
    (fun s => Valid M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) (s 1) ∧
      SignedRoot M sign (s 5) (s 1) (s 9) (s 6))
    (by apply ZFCModel.D.both
        · unfold Valid Clear Rejects Read
          int16410
        · apply rootD)
  change M.Rel (M.power M.omega) Y T (fun a b =>
    Valid M A L K I z B D a b ∧ SignedRoot M sign I b x z) at r
  refine ⟨Y,T,byr,?_,r.1,?_⟩
  · intro a b ar bY missing
    have bm := (byr _).mp bY
    have eω := M.laws.infinity.1.1
    by_cases valid : Valid M A L K I z B D a b
    · have noRoot : ¬SignedRoot M sign I b x z :=
        fun p => missing ((r.2 _ _ ar bY).mpr ⟨valid,p⟩)
      let i := M.app I x
      have iw := (book.idx.2 _ root).1
      refine ⟨M.empty,M.succ i,eω,M.laws.infinity.1.2 _ iw,?_⟩
      intro a' b' ar' bY' _ p hit
      have read := read_near book (v := z) root ((M.mem_succ _ _).mpr (.inr rfl))
        bm ((byr _).mp bY') p
      exact noRoot ((signed_root_congr read).mpr ((r.2 _ _ ar' bY').mp hit).2)
    · obtain ⟨j,n,jw,nw,around⟩ := invalid_open book ar bm valid
      exact ⟨j,n,jw,nw,fun a' b' ar' bY' h p hit =>
        around _ _ ((byr _).mp bY') h p ((r.2 _ _ ar' bY').mp hit).1⟩
  intro a ar
  constructor
  · rintro ⟨b,bY,hit⟩
    obtain ⟨ok,signed⟩ := (r.2 _ _ ar bY).mp hit
    have h := actual_certificate_reads_lit book w ((byr _).mp bY) ok _ root
    cases sign
    · exact (not_congr h).mp signed
    · exact h.mp signed
  · intro has
    obtain ⟨F,ev,rd⟩ := solved w K a
    obtain ⟨b,bm,valid,h⟩ := actual_certificate_of_settled book ar ev
    have bY := (byr _).mpr bm
    have read := (h _ root).trans ((rd _).trans (and_iff_right root))
    refine ⟨b,bY,(r.2 _ _ ar bY).mpr ⟨valid,?_⟩⟩
    cases sign
    · exact (not_congr read).mpr has
    · exact read.mpr has

/-- The literal original internal Borel set is represented by a closed
projection in the same model. Either polarity is available, so the
negative matrix need not be separately reconstructed as a Borel code. -/
theorem internal_borel_closed_both (h : BorelC M S) (sign : Bool) :
    ∃ Y T, Baire M Y ∧ Rank.Height.closed M Y T ∧
      (∀ k, M.mem k T → ∃ a b, real M a ∧ M.mem b Y ∧ k = M.ordered a b) ∧
      ∀ a, real M a →
        ((∃ b, M.mem b Y ∧ M.atPair T a b) ↔
          (if sign then M.mem a S else ¬M.mem a S)) := by
  obtain ⟨A,L,K,x,_,f,_,w,root,reads⟩ := circuit_of_borel h
  obtain ⟨Y,T,b,c,d,project⟩ := internal_nor_closed_body w root K sign
  refine ⟨Y,T,b,c,d,?_⟩
  intro a ar
  refine (project _ ar).trans ?_
  cases sign
  · exact not_congr (reads _ ar).symm
  · exact (reads _ ar).symm

theorem internal_borel_analytic_projection (h : BorelC M S) : Rank.Height.analyticSet M S := by
  obtain ⟨Y,T,b,c,d,p⟩ := internal_borel_closed_both h true
  refine ⟨Y,T,b,c,d,?_⟩
  intro t
  exact ⟨fun mem => ⟨h.1 _ mem,(p _ (h.1 _ mem)).mpr mem⟩,fun ⟨r,hit⟩ => (p _ r).mp hit⟩

end IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
