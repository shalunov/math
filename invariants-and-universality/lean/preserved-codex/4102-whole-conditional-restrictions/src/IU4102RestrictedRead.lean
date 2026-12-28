import IU4102RestrictedRender

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i c c' p p' q q' : M.obj} {m n l r U V' : N M}

open IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerSpine IU4101DepthSort
variable {a b u z j : N M}

variable {R : N M → N M → Prop}

theorem read_word_match (au : active s.P u) (az : active s.P z)
    (pr : IU4102.succ (rank s.P.I u) (rank s.P.I z))
    (some : ∃ U V', R U V')
    (test : ∀ U V', R U V' → Cross s.P s.B s.C s.E d t u U V')
    (cover : ∀ x, M.mem x H → ∃ U V', R U V' ∧ Occurs s d u U x)
    (runs : ∀ U V', R U V' → render s d u z U a = render s t u z V' b) :
    WordMatch s H d t u z a b := by
  obtain ⟨g,l,q⟩ := some
  have len := (render_read s d u z g a).1.symm.trans
    ((congrArg lo (runs g l q)).trans (render_read s t u z l b).1)
  refine ⟨len,?_⟩
  intro j hj
  have dig (U V' : N M) (p : R U V') :
      atomAt s d u z U (look a j) = atomAt s t u z V' (look b j) :=
    ((render_read s d u z U a).2 j hj).symm.trans
      ((congrArg (fun y => look y j) (runs U V' p)).trans ((render_read s t u z V' b).2 j (len ▸ hj)))
  have rd := atom_read s au az pr
  refine ⟨(rd d g _).2.1.symm.trans ((congrArg lo (dig g l q)).trans (rd t l _).2.1),?_⟩
  intro x hx
  obtain ⟨U,V',p,i,lt,rfl⟩ := cover _ hx
  have cp' := test _ _ p
  have e := congrArg (fun y => look (hi y) i) (dig U V' p)
  rw [(rd d U _).2.2.2 i lt,(rd t V' _).2.2.2 i (cp'.1 ▸ lt),← cp'.2 i lt] at e
  exact e

def KeysSeen (s : Setting M) (H d : M.obj) (u a U : N M) : Prop :=
  ∀ j, j < lo (triples a) → KeptBy s H d u a j →
    Occurs s d u U (symbolAt s.P s.B s.C s.E d u (lo (oldTriple a j)))

theorem kept_filter (on : Within s H d u U) (keys : KeysSeen s H d u a U) :
    filterIndex s.P s.B s.C s.E d u U (triples a) = keptAt s H d u a := by
  apply positions_congr_inside (seen_test s d u U a) (kept_by_code s H d u a)
  intro j hj
  refine ⟨seen_sub s a on j,fun e => ?_⟩
  obtain ⟨l,hl,eq⟩ := keys j hj e
  exact ⟨l,hl,eq.symm⟩

theorem kept_rows_at (au : active s.P u) (sr : sRank a = u) (rr : rRank a = z)
    (on : Within s H d u U) (keys : KeysSeen s H d u a U) :
    lo (rowsOf s d a U) = lo (keptAt s H d u a) ∧
      ∀ j, j < lo (keptAt s H d u a) →
        look (rowsOf s d a U) j = displayedRow s d u z U a (look (keptAt s H d u a) j) := by
  rw [← kept_filter s on keys]
  exact rows_read s au sr rr _ _

theorem read_restriction_match (au : active s.P u) (az : active s.P z)
    (pr : IU4102.succ (rank s.P.I u) (rank s.P.I z))
    (left : sRank a = u ∧ rRank a = z) (right : sRank b = u ∧ rRank b = z)
    (some : ∃ U V', R U V')
    (test : ∀ U V', R U V' → Cross s.P s.B s.C s.E d t u U V')
    (cover : ∀ x, M.mem x H → ∃ U V', R U V' ∧ Occurs s d u U x)
    (allowed : ∀ U V', R U V' → Within s H d u U)
    (keys : ∀ U V', R U V' → KeysSeen s H d u a U ∧ KeysSeen s H t u b V')
    (runs : ∀ U V', R U V' → restriction s.P s.T s.B s.C s.E d (withTests a U) =
      restriction s.P s.T s.B s.C s.E t (withTests b V')) :
    RestrictionMatch s H d t u z a b := by
  have fields (U V' : N M) (p : R U V') :
      integer a = integer b ∧ parentAt s d u z a U = parentAt s t u z b V' ∧
      render s d u z U (main a) = render s t u z V' (main b) ∧
      rowsOf s d a U = rowsOf s t b V' := by
    have eq := runs _ _ p
    rw [fields_trial s left.1 left.2,fields_trial s right.1 right.2] at eq
    exact ⟨(pair_split eq).1,(pair_split (pair_split eq).2).1,pair_split (pair_split (pair_split eq).2).2⟩
  obtain ⟨g,l,q⟩ := some
  have word {m n : N M} := read_word_match s (a:=m) (b:=n) au az pr ⟨g,l,q⟩ test cover
  have base := fields g l q
  have pa := base.2.1
  unfold parentAt at pa
  have absent : lo (parentPart a) = 0 ↔ lo (parentPart b) = 0 := by
    split at pa <;> split at pa
    · exact iff_of_true (by assumption) (by assumption)
    · exact (nz (pair_split pa).1.symm).elim
    · exact (nz (pair_split pa).1).elim
    exact iff_of_false (by assumption) (by assumption)
  have leftRows (U V' : N M) (p : R U V') :=
    kept_rows_at s au left.1 left.2 (allowed _ _ p) (keys _ _ p).1
  have rightRows (U V' : N M) (p : R U V') :=
    kept_rows_at s au right.1 right.2 (show Within s H t u V' from fun j hj =>
      ((test _ _ p).2 _ ((test _ _ p).1.symm ▸ hj)) ▸
        allowed _ _ p _ ((test _ _ p).1.symm ▸ hj)) (keys _ _ p).2
  have count := (leftRows _ _ q).1.symm.trans
    ((congrArg lo base.2.2.2).trans (rightRows _ _ q).1)
  refine ⟨base.1,absent,?_,word (fun U V' p => (fields _ _ p).2.2.1),count,?_⟩
  · intro ne
    rw [ite_eq_right ne,ite_eq_right (mt absent.mpr ne)] at pa
    refine ⟨(pair_split (pair_split pa).2).1,word ?_⟩
    intro U V' p
    have eq := (fields _ _ p).2.1
    rw [parentAt,parentAt,ite_eq_right ne,ite_eq_right (mt absent.mpr ne)] at eq
    exact (pair_split (pair_split eq).2).2
  intro j hj
  have read (U V' : N M) (p : R U V') :=
    ((leftRows _ _ p).2 j hj).symm.trans
      ((congrArg (fun y => look y j) (fields _ _ p).2.2.2).trans
       ((rightRows _ _ p).2 j (count ▸ hj)))
  have kept := (member_positions (kept_by_code s H d u a) (lo (triples a)) _).mp ⟨j,hj,rfl⟩
  have occ := (keys _ _ q).1 _ kept.1 kept.2
  have row := read _ _ q
  unfold displayedRow at row
  refine ⟨places_inj s au (test _ _ q) occ (pair_split row).1,(pair_split (pair_split row).2).1,word ?_⟩
  intro U V' p
  have cur := read _ _ p
  unfold displayedRow at cur
  exact (pair_split (pair_split cur).2).2

#print axioms read_word_match
#print axioms read_restriction_match
end IU4102PreparedSplit
