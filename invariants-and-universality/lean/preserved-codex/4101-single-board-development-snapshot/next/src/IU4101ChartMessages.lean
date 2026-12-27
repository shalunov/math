import IU4101ChartBlocks
open IU4101NumericBorelTrace IU4101CanonicalUpperBorel IU4101InternalEnumeration IU4101FirstAlphabetBorel IU4101OrdinalWords
open IU4101OrdinalRecordRoster IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101LimitMarkerDigits IU4101LimitLocation
open IU4101PhysicalConeAction IU4101ActualAddressDepth
open IU4101MarkerOwnership IU4101LimitActualDigits IU4101ParentWordLift IU4101LimitAlphabet IU4101LimitMessages IU4101LimitFreeBranch IU4101LimitSlotBorel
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


def spool (s : Setting M) (d : M.obj) (r i w j z : N M) :=
  append z (block s d r i (symbols s d r w j))

theorem spool_num {D : Γ → M.obj} {r i w j z : Γ → N M}
    (d : V A D) (u : Num A r) (v : Num A i) (a : Num A w) (b : Num A j) (c : Num A z) :
    Num A (fun t => spool s (D t) (r t) (i t) (w t) (j t) (z t)) :=
  append_code c (block_num s d u v (decode_num s d u (a.look b)))

def message (s : Setting M) (d : M.obj) (r i w : N M) := iter (emptyNum M) (spool s d r i w)

theorem message_num {D : Γ → M.obj} {r i w j : Γ → N M}
    (d : V A D) (u : Num A r) (v : Num A i) (a : Num A w) (b : Num A j) :
    Num A (fun t => message s (D t) (r t) (i t) (w t) (j t)) :=
  Num.iter (s:=fun t j z => spool s (D t) (r t) (i t) (w t) j z) (Num.const _) b
    (spool_num s d.up.up u.up.up v.up.up a.up.up (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

theorem message_graph :
    Fun s (fun d q => message s d (lo q) (lo (hi q)) (hi (hi q)) (lo (hi (hi q)))) := by
  let f := fun d q => spool s d (lo (lo q)) (lo (hi (lo q))) (hi (hi (lo q))) (lo (hi q)) (hi (hi q))
  have df : Internal f := fun d q => spool_num s d q.lo.lo q.lo.hi.lo q.lo.hi.hi q.hi.lo q.hi.hi
  have y := Graph.pull (symbols_graph s) (g:=fun q => cp (lo (lo q)) (cp (hi (hi (lo q))) (lo (hi q))))
    (fun q => q.lo.lo.cp (q.lo.hi.hi.cp q.hi.lo))
  have z := Graph.after (pair (static s.P s.basis (f:=fun q => lo (lo q)) (fun q => q.lo.lo))
    (pair (static s.P s.basis (f:=fun q => lo (hi (lo q))) (fun q => q.lo.hi.lo)) y)) (block_graph s)
  have g := binary (static s.P s.basis (f:=fun q => hi (hi q)) (fun q => q.hi.hi)) z append
    (fun a b => append_code a b)
  have fg : Fun s f := Presented.congr g (fun _ _ _ => by simp only [f,spool,lo_cp,hi_cp])
  have v := graph_iter s.P s.basis (b:=fun _ => emptyNum M) (n:=fun q => lo (hi (hi q)))
    (fun _ => Num.const _) (fun q => q.hi.hi.lo) df fg
  refine Presented.congr v (fun d _ q => ?_)
  have e : traceStep f d (lo q) = spool s d (lo (lo q)) (lo (hi (lo q))) (hi (hi (lo q))) := by
    funext i z
    simp only [traceStep,f,lo_cp,hi_cp]
  rw [IU4101FiniteRenderBorel.run,e]
  rfl

theorem message_exact (hr : Lim s r) (hd : M.mem d s.P.X) (i w : N M) :
    message s d r i w (lo w) =
    messageNum s.P s.L s.W s.B s.C s.E d r i i (lo w) (wordAt s.P s.B s.C s.E d r w) := by
  let y := wordAt s.P s.B s.C s.E d r w
  let F (j : N M) := j ≤ lo w → message s d r i w j = messageNum s.P s.L s.W s.B s.C s.E d r i i j y
  have dc : D (base M) (fun a => F (asN M a)) := by
    let j := Num.norm (V.root M)
    exact (j.le (Num.const (lo w))).imp
      ((message_num s (V.const d) (Num.const r) (Num.const i) (Num.const w) j).eq
      (message_num_code s.P s.L s.W s.B s.C s.E (V.const d) (V.const y) (Num.const r)
        (Num.const i) (Num.const i) j))
  have st : Step (spool s d r i w) := fun a b => spool_num s (V.const d) (Num.const r) (Num.const i) (Num.const w) a b
  apply D.ind (r:=F) dc _ _ _ (.inl rfl)
  · intro _
    rw [message,iter_zero _ st,message_zero]
  intro j ih le
  have lt : j < lo w := tll (ltS.mpr (.inl rfl)) le
  have recEq := ih (.inr lt)
  unfold message at recEq ⊢
  rw [iter_succ _ st,recEq,message_succ,spool,block_exact s hr hd,symbols_exact s hr d lt]
  rfl

end IU4101Chart
