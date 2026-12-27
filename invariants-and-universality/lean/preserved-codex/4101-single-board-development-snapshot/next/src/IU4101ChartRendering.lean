import IU4101ChartEquations
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint
open IU4101ParentedValueBank IU4101ActualSuccessorNOR IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101ParentWordLift
open IU4101SuccessorAlphabet IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101PhysicalLookupJoin IU4101UpperRenderedWord IU4101Lock
open IU4101RenderVectors IU4101PhysicalLabelWord IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101TypedGuardTests IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords
open IU4101PhysicalFreeze IU4101CoreRequestSequence IU4101SingleMatching IU4101SingleTreeDock
open IU4101TemporaryTreeCompletion IU4101MatchingCertificate IU4101FiniteBasis
open IU4101ClosedShapeCode IU4101SignedBasis IU4101Fusion IU4102.Native Classical
open IU4101FiniteRenderBorel IU4101CircuitExtension IU4101UniformRawLeaf
open IU4101LimitRungClasses IU4101UniformRankEquations IU4101MarkerSpine IU4101LookupPoolAlignment
noncomputable section
namespace IU4101Chart
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 65000000
set_option maxRecDepth 18000

variable (s : Setting M) (h : Batch M) {D₀ d t x y : M.obj} {a b r k l n m j : N M}


variable {s : Setting M} {u v U V' : N M}
structure Adj (s : Setting M) (d t : M.obj) (u v : N M) : Prop where
  au : active s.P u
  av : active s.P v
  pr : IU4102.succ (rank s.P.I u) (rank s.P.I v)
  hd : M.mem d s.P.X
  ht : M.mem t s.P.X
  eq : Alphabet s.P s.B s.C s.E d u = Alphabet s.P s.B s.C s.E t u

theorem collected {f : M.obj → N M → N M} (df : Internal f)
    (d t : M.obj) (x y n : N M) (same : ∀ j : N M, j < n → f d (cp x j) = f t (cp y j)) :
    collect f d x n = collect f t y n := by
  let Q (i : N M) := i ≤ n → collect f d x i = collect f t y i
  have dc : D (base M) (fun a => Q (asN M a)) := by
    let i := Num.norm (V.root M)
    exact (i.le (Num.const n)).imp ((collect_code df (V.const d) (Num.const x) i).eq
      (collect_code df (V.const t) (Num.const y) i))
  apply D.ind (r:=Q) dc _ _ _ (.inl rfl)
  · intro _
    rw [collect_zero df,collect_zero df]
  intro j ih lt
  rw [collect_succ df,collect_succ df,same j (Sle.mp lt),ih (.inr (Sle.mp lt))]

def atomAt (s : Setting M) (d : M.obj) (u v U a : N M) := letterRender s.P s.T s.B s.C s.E d (packet u v U a)

theorem atom_read (s : Setting M) (au : active s.P u) (av : active s.P v)
    (pr : IU4102.succ (rank s.P.I u) (rank s.P.I v)) (d : M.obj) (U a : N M) :
    let p := aliasFor s.P s.B s.C s.E d u v a
    let z := atomAt s d u v U a
    symbolAt s.P s.B s.C s.E d v a = IU4101SuccessorAlphabet.letter s.P s.B s.C s.E d u v p ∧
    lo z = tag p ∧ lo (hi z) = lo U ∧
      ∀ j : N M, j < lo U → look (hi z) j =
        rho s.P s.B s.C s.E d (plane s.P s.T v) u v p (symbolAt s.P s.B s.C s.E d u (look U j)) := by
  have e := letter_render_exact (B:=s.B) (C:=s.C) (E:=s.E) (D:=d) (T:=s.T) (q:=packet u v U a)
    (P:=s.P) (by rw [sRank,packet,lo_cp]; exact au)
    (by rw [rRank,packet,hi_cp,lo_cp]; exact av)
    (by simp only [sRank,rRank,packet,lo_cp,hi_cp]; exact pr)
  dsimp only at e
  rw [alias_static] at e
  simpa only [atomAt,packet,IU4101RenderedRestrictionWords.datum,sRank,rRank,tests,lo_cp,hi_cp] using e

theorem atom_profile (e : Adj s d t u v) (a b : N M) :
    symbolAt s.P s.B s.C s.E d v a = symbolAt s.P s.B s.C s.E t v b ↔
    let p := aliasFor s.P s.B s.C s.E d u v a
    let q := aliasFor s.P s.B s.C s.E t u v b
    tag p = tag q ∧ ∀ x, M.mem x (Alphabet s.P s.B s.C s.E d u) →
      rho s.P s.B s.C s.E d (plane s.P s.T v) u v p x = rho s.P s.B s.C s.E t (plane s.P s.T v) u v q x := by
  rw [(atom_read s e.au e.av e.pr d 0 a).1,(atom_read s e.au e.av e.pr t 0 b).1]
  exact (profile s e.av e.pr e.au (plane_at s (active_mem e.av) e.pr) e.hd e.ht e.eq _ _).symm

theorem atom_equal (e : Adj s d t u v) (testsEq : Cross s.P s.B s.C s.E d t u U V')
    (equal : symbolAt s.P s.B s.C s.E d v a = symbolAt s.P s.B s.C s.E t v b) :
    atomAt s d u v U a = atomAt s t u v V' b := by
  obtain ⟨tagEq,all⟩ := (atom_profile e a b).mp equal
  have rd := atom_read s e.au e.av e.pr
  have fields := (rd d U a).2.1.trans (tagEq.trans (rd t V' b).2.1.symm)
  have keys (j : N M) (lt : j < lo U) :
      look (hi (atomAt s d u v U a)) j = look (hi (atomAt s t u v V' b)) j := by
    rw [(rd d U a).2.2.2 _ lt,(rd t V' b).2.2.2 _ (testsEq.1 ▸ lt),← testsEq.2 _ lt]
    exact all _ ((alphabet_members _ _ _ _ _ _ _).mpr ⟨_,rfl⟩)
  simp only [atomAt,letterRender,lo_cp,hi_cp] at fields keys ⊢
  rw [fields]
  congr 1
  have len (p w : N M) : tests (packet u v w p) = w := by simp only [packet,tests,lo_cp,hi_cp]
  rw [len,len,← testsEq.1]
  apply collected (cell_code s.P s.T s.B s.C s.E)
  intro j lt
  have z := keys j lt
  rw [len,len,collect_read (cell_code _ _ _ _ _) _ _ _ _ lt,
    collect_read (cell_code _ _ _ _ _) _ _ _ _ (testsEq.1 ▸ lt)] at z
  exact z

end IU4101Chart
