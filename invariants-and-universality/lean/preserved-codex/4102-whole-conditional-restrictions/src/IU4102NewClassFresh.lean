import IU4102NewClassLocal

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
set_option maxHeartbeats 86000000
set_option maxRecDepth 22000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i j c c' p p' q q' : M.obj} {m n l r U V' : N M}

open IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerSpine IU4101DepthSort
variable {a b u z : N M}

open IU4101PhysicalCandidate IU4101OrdinalWords IU4101LimitActualPath IU4101TwoSortStage

open IU4101RankLabelledDemands IU4101PhysicalInteger IU4101PhysicalWordSemantics
open IU4101RecordPayloadIdentity IU4101CanonicalDemandTransfer IU4101UpperSemanticPlacement
open IU4101CanonicalRawPoint IU4101OrderedNumericWords IU4101PhysicalMainWindow
open IU4101MixedPhysicalPlacement IU4101ActualMixedChild IU4101LookupBank IU4101MarkerOwnership
variable {K : M.obj} {low up downBits upBits part bound W : N M}

/-- A large visible integer excludes whole classes, including all other
representatives of every previously selected class. -/
structure FreshClass (s : Setting M) (H d k i : M.obj) (bound n : N M) : Prop where
  large : bound < integer (full s d i n)
  above : bound < n
  other : ∀ l, l ≤ bound → ¬ Restricted s H d d k i n l

def classGuard (d i : M.obj) (bound : N M) :=
  plus bound (stack (fun m => integer (full s d i m)) (S bound))

theorem fresh_class (k H : M.obj) (big : classGuard s d i bound < integer (full s d i n)) :
    FreshClass s H d k i bound n := by
  have ok : Inside (fun m => integer (full s d i m)) := graph_exists
    (all_packet_code s.P s.L s.W s.B s.C s.E (V.const d) (V.const i)
      (Num.norm (V.root M))).hi.hi.hi.hi.lo
  have lt (l : N M) (lb : l ≤ bound) : integer (full s d i l) < integer (full s d i n) :=
    llt (ll (stack_traces_bound ok (ltS.mpr lb)) (leQ _ _)) big
  exact ⟨llt (leP _ _) big,(IU823FO.total n bound).resolve_left (fun h => ir _ (lt n h)),
    fun l lb same => ne_of_lt (lt l lb) (restricted_integer s same).symm⟩

theorem ClassTargets.whole (act : Actual s h D₀) (hd : M.mem d s.P.X)
    (ij : IU4102.succ i j)
    (onH : ∀ x, x < lo low → Over s H d k (hi (term (bookOf s h) d k (look low x))))
    (left : ∀ x y, x < lo low → y < lo low → x ≠ y → look low x ≠ look low y)
    (present : ∀ x, x < lo up → M.mem j s.P.a)
    (right : ∀ x y, x < lo up → y < lo up → x ≠ y → look up x ≠ look up y) :
    ClassTargets s h H (alphabet (bookOf s h) d i) d k i j low up :=
  ⟨onH,left,present,fun x y hx hy ne same => right x y hx hy ne
    ((whole_unique s h act hd (present x hx) ij).mp same)⟩

/-- Whole-alphabet upper tests give a fresh class over any lower
alphabet. This includes ordinary successor vertices and extra classes. -/
theorem arbitrary_class (act : Actual s h D₀) (hd : M.mem d s.P.X) (ia : M.mem i s.P.a)
    (ki : IU4102.succ k i) (ij : IU4102.succ i j)
    (target : ClassTargets s h H (alphabet (bookOf s h) d i) d k i j low up)
    (m downBits upBits part bound : N M) :
    ∃ n : N M, Siblings M.omega s.P.a s.L s.W i m.v n.v ∧
      lo (integer (full s d i n)) = part ∧ FreshClass s H d k i bound n ∧
      ClassBitsAt s h d k i j low up downBits upBits n := by
  obtain ⟨n,y,_,sib,hp,big,eq,_,_,bits⟩ := class_from s h act hd ia ki ij target
    (fun _ _ => (alphabet_members _ _ _ _ _ _ _).mpr ⟨_,rfl⟩)
    m (cp 0 0) _ downBits upBits part (classGuard s d i bound) (empty_rows s d _)
  exact ⟨n,sib,(congrArg lo eq).trans hp,fresh_class s k H (eq.symm ▸ big),bits⟩

/-- Preserve a one-sided class kind under the requested parent. -/
theorem local_class (act : Actual s h D₀) (e : Earlier s h d t k) (ia : M.mem i s.P.a)
    (ki : IU4102.succ k i) (ij : IU4102.succ i j) (kind : LocalOnly s h d t k i)
    (target : ClassTargets s h (shared (bookOf s h) d t k)
      (alphabet (bookOf s h) d i) d k i j low up)
    (m downBits upBits part bound : N M) :
    ∃ n : N M, Siblings M.omega s.P.a s.L s.W i m.v n.v ∧
      lo (integer (full s d i n)) = part ∧
      FreshClass s (shared (bookOf s h) d t k) d k i bound n ∧
      (¬ ∃ l, Restricted s (shared (bookOf s h) d t k) d t k i n l) ∧
      ClassBitsAt s h d k i j low up downBits upBits n := by
  obtain ⟨r,alone⟩ := kind
  obtain ⟨n,y,_,sib,hp,big,eq,_,read,bits⟩ := class_from s h act e.left ia ki ij target
    (fun _ _ => (alphabet_members _ _ _ _ _ _ _).mpr ⟨_,rfl⟩)
    m (main (full s d i r)) _ downBits upBits part (classGuard s d i bound)
    (full_distinct s ia ki d r)
  exact ⟨n,sib,(congrArg lo eq).trans hp,fresh_class s _ _ (eq.symm ▸ big),
    local_persists s h act e ia ki alone read,bits⟩

/-- The extra row tests common lower words over B'. No higher rank is
required. -/
theorem extra_class (act : Actual s h D₀) (e : Earlier s h d t k)
    (ja : M.mem j s.P.a) (ij : IU4102.succ i j)
    (onH : ∀ x, x < lo low → Over s (extraAlphabet s h d t k i) d i
      (hi (term (bookOf s h) d i (look low x))))
    (distinct : ∀ x y, x < lo low → y < lo low → x ≠ y → look low x ≠ look low y)
    (m bits part bound : N M) :
    ∃ n : N M, Siblings M.omega s.P.a s.L s.W j m.v n.v ∧
      lo (integer (full s d j n)) = part ∧
      FreshClass s (extraAlphabet s h d t k i) d i j bound n ∧
      ∀ x, x < lo low → answer s h d i j n (look low x) = IU823FO.bool (look bits x) := by
  obtain ⟨o,jo⟩ := IU4103.adjunction s.P.H j j
  have target := ClassTargets.whole s h act e.left (i:=j) (j:=o) jo onH distinct
    (up:=0) (fun x hx => (lt0 _ (lo_zero ▸ hx)).elim) (fun _ _ hx => (lt0 _ (lo_zero ▸ hx)).elim)
  obtain ⟨n,sib,hp,fr,ans,_⟩ := arbitrary_class s h act e.left ja ij jo target m bits 0 part bound
  exact ⟨n,sib,hp,fr,ans⟩

#print axioms fresh_class
#print axioms ClassTargets.whole
#print axioms arbitrary_class
#print axioms local_class
#print axioms extra_class

end IU4102PreparedSplit
