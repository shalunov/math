import DouchaBaseImage16410
import DouchaSlimToSimple16410

/-! Literal intersection of the two actual signed factor subgroups,
and first-order selection of the nonidentity residue of one node. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 46000000
set_option maxRecDepth 16000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster FreeWord
variable {M : ZFCModel.{0}}

theorem signed_factor_overlap {A C D X : M.obj}
    (B : SignedGroupChart M A) (L : SignedGroupChart M C)
    (R : SignedGroupChart M D) (U : SignedGroupChart M X)
    (bU : M.sub A X)
    (lU : M.sub L.group.carrier U.group.carrier)
    (sourceOverlap : ∀ x, M.mem x C → M.mem x D → M.mem x A) :
    ∀ w, M.mem w L.group.carrier → M.mem w R.group.carrier → M.mem w B.group.carrier := by
  intro w left right
  obtain ⟨n,f,rfl,hn,F,red⟩ := (U.word_iff w).mp (lU _ left)
  have lf := ((code_read.mp ((L.word_iff _).mp left)).2.1 : M.Map f n L.letters)
  have rf := ((code_read.mp ((R.word_iff _).mp right)).2.1 : M.Map f n R.letters)
  have read (j : M.obj) (jn : M.mem j n) : M.mem (M.app f j) B.letters := by
    obtain ⟨a,s,ha,hs,eq⟩ := (L.signed.letters _).mp (lf.2 _ jn).1
    have hD := ((literal_signed_letter_iff R.signed).mp (eq ▸ (rf.2 _ jn).1)).1
    exact eq.symm ▸ (literal_signed_letter_iff B.signed).mpr ⟨sourceOverlap _ ha hD,hs⟩
  exact (B.word_iff _).mpr ((base_word_code_iff B.signed U.signed bU hn F red).mpr
    ((signed_letters_in_iff_read F).mpr read))

def RawSymRows (M : ZFCModel.{0}) (z id N depth paths lo hi r t i : M.obj) : Prop :=
  RawResidue M z N depth paths lo hi t i ∧ ¬M.atPair r i id

theorem dRawSymRows (M : ZFCModel.{0}) (z id N depth paths lo hi r t i : Nat) :
    M.D (fun e => RawSymRows M (e z) (e id) (e N) (e depth) (e paths) (e lo) (e hi) (e r) (e t) (e i)) := by
  unfold RawSymRows
  exact (dRawResidue M z N depth paths lo hi t i).both (D.atPair M r i id).neg

structure SymRowRoster (M : ZFCModel.{0}) (U : GroupCode M)
    (n N depth paths lo hi r t set m ranks : M.obj) : Prop where
  read : ∀ i, M.mem i set ↔ M.mem i n ∧ NodeResidue M N depth paths lo hi t i ∧ M.app r i ≠ U.id
  rank : ActionRoster M set set m ranks
  order : ∀ i j, M.mem i m → M.mem j m → (M.mem i j ↔ M.mem (M.app ranks i) (M.app ranks j))

theorem sym_row_roster {U : GroupCode M}
    {B n q N space parent depth paths lo hi val t r : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (tn : M.mem t N) (W : M.Map r n U.carrier) :
    ∃ A m ranks, SymRowRoster M U n N depth paths lo hi r t A m ranks := by
  let env := push M.empty (push U.id (push N (push depth (push paths (push lo (push hi (push r (M.env t))))))))
  obtain ⟨A,Tread⟩ := M.cut n env (fun e =>
    RawSymRows M (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) (e 9) (e 0))
    (dRawSymRows M 1 2 3 4 5 6 7 8 9 0)
  change ∀ i, M.mem i A ↔ M.mem i n ∧ RawSymRows M M.empty U.id N depth paths lo hi r t i at Tread
  have read (i : M.obj) : M.mem i A ↔ M.mem i n ∧ NodeResidue M N depth paths lo hi t i ∧ M.app r i ≠ U.id := by
    rw [Tread i]
    constructor
    · rintro ⟨in',raw,bad⟩
      exact ⟨in',(raw_residue_iff U T tn).mp raw,fun eq => bad (eq ▸ (W.2 _ in').2)⟩
    · rintro ⟨in',ri,bad⟩
      exact ⟨in',(raw_residue_iff U T tn).mpr ri,fun eq => bad (map_at W eq)⟩
  obtain ⟨m,ranks,R⟩ := sorted_action_roster (rights:=A) hn (fun i h => ((read i).mp h).1)
  refine ⟨A,m,ranks,read,R,?_⟩
  intro i j im jm
  have iA := (R.map.2 _ im).1
  have jA := (R.map.2 _ jm).1
  exact (R.order _ _ im jm).trans ⟨fun h =>
    h.elim (fun e => e.2.elim (fun bad => (bad jA).elim) id) (fun e => (e.1 iA).elim),
    fun h => .inl ⟨iA,.inr h⟩⟩

theorem selected_rows_one_factor {B L R U : GroupCode M}
    {d e n flags costs N space parent depth paths lo hi x y l r p q val t : M.obj}
    (D : SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x y l r p q val)
    (simple : ∀ i, M.mem i n → M.mem (M.app r i) B.carrier → M.app r i = U.id)
    (overlap : ∀ w, M.mem w L.carrier → M.mem w R.carrier → M.mem w B.carrier)
    (tn : M.mem t N) :
    (∀ i, M.mem i n → NodeResidue M N depth paths lo hi t i → M.app r i ≠ U.id →
      SameFactorCut M L d (M.app l i) (M.app r i) (M.app costs i)) ∨
    (∀ i, M.mem i n → NodeResidue M N depth paths lo hi t i → M.app r i ≠ U.id →
      SameFactorCut M R e (M.app l i) (M.app r i) (M.app costs i)) := by
  rcases D.balance.factor t tn with left|right
  · refine .inl (fun i in' ri nz => (D.paired i in').elim id ?_)
    rintro ⟨rr,_,_,inR,_⟩
    exact (nz (simple _ in' (overlap _ (left _ ri) inR))).elim
  · refine .inr (fun i in' ri nz => (D.paired i in').elim ?_ id)
    rintro ⟨rr,_,_,inL,_⟩
    exact (nz (simple _ in' (overlap _ inL (right _ ri)))).elim

end IU16410.DouchaMixed
