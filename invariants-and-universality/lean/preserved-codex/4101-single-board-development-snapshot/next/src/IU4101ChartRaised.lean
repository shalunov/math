import IU4101ChartNames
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


theorem digit_num {D : Γ → M.obj} {r a j : Γ → N M} (d : V A D) (u : Num A r) (q : Num A a) (i : Num A j) :
    Num A (fun t => digitNumber s (D t) (r t) (a t) (j t)) :=
  token_code s u q i (locate_num s d u q.hi i)

theorem digit_graph : Fun s (fun d q => digitNumber s d (lo q) (lo (hi q)) (hi (hi q))) := by
  have g := Graph.pull (locate_graph s) (g:=fun q => cp (lo q) (cp (hi (lo (hi q))) (hi (hi q))))
    (fun q => q.lo.cp (q.hi.lo.hi.cp q.hi.hi))
  have c := binary (static s.P s.basis (f:=id) (fun q => q)) g
    (fun q y => digitToken s (lo q) (lo (hi q)) (hi (hi q)) y)
    (fun q y => token_code s q.lo q.hi.lo q.hi.hi y)
  exact Presented.congr c (fun _ _ _ => by simp only [digitNumber,id,lo_cp,hi_cp])

def raised (s : Setting M) (d : M.obj) (r i q j : N M) :=
  let u := rungIndex s.P s.L r j
  let v := rungIndex s.P s.L r i
  normal s d v (liftName s.P u v (digitNumber s d r q j))

theorem raised_num {D : Γ → M.obj} {r a j i : Γ → N M}
    (d : V A D) (u : Num A r) (v : Num A i) (q : Num A a) (z : Num A j) :
    Num A (fun t => raised s (D t) (r t) (i t) (a t) (j t)) :=
  let w := rung_index_code s.P s.L u v
  normal_num s d w (lift_name_code s.P (rung_index_code s.P s.L u z) w (digit_num s d u q z))

theorem raised_graph :
    Fun s (fun d q => raised s d (lo q) (lo (hi q)) (lo (hi (hi q))) (hi (hi (hi q)))) := by
  have a := Graph.pull (digit_graph s) (g:=fun q => cp (lo q) (hi (hi q))) (fun q => q.lo.cp q.hi.hi)
  let v := fun q => rungIndex s.P s.L (lo q) (lo (hi q))
  let u := fun q => rungIndex s.P s.L (lo q) (hi (hi (hi q)))
  have c := binary (static s.P s.basis (f:=id) (fun q => q)) a
    (fun q y => cp (v q) (liftName s.P (u q) (v q) y)) (fun q y =>
      let w := rung_index_code s.P s.L q.lo q.hi.lo
      w.cp (lift_name_code s.P (rung_index_code s.P s.L q.lo q.hi.hi.hi) w y))
  exact Presented.congr (Graph.after c (normal_graph s))
    (fun _ _ _ => by simp only [raised,v,u,id,lo_cp,hi_cp])

theorem raised_exact (hr : Lim s r) (hd : M.mem d s.P.X) {i : N M} (lt : j < i) (q : N M) :
    raised s d r i q j =
    nameOf s.P s.B s.C s.E d (rungIndex s.P s.L r i) (liftedDigit s.P s.L s.W s.B s.C s.E d r i q j) := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  have ua := (IU4101Lock.rung_info s hr.1 hr.2 j).1
  have va := (IU4101Lock.rung_info s hr.1 hr.2 i).1
  have le := rung_mono s.trees.height s.trees.ladders diag hr.1 hr.2 (.inr lt)
  rw [raised,normal,ite_eq_left va,liftedDigit,← token_exact s hr hd]
  exact congrArg (nameOf s.P s.B s.C s.E d (rungIndex s.P s.L r i))
    (lift_obj_read s.trees.height ua va le ⟨digitNumber s d r q j,rfl,rfl⟩).symm

end IU4101Chart
