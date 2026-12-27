import IU4101ChartRaised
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
set_option maxHeartbeats 650000
set_option maxRecDepth 18000

variable (s : Setting M) (h : Batch M) {D₀ d t x y : M.obj} {a b r k l n m j : N M}


def block (s : Setting M) (d : M.obj) (r i q : N M) := tab i (raised s d r i q)

theorem block_num {D : Γ → M.obj} {r a i : Γ → N M} (d : V A D) (u : Num A r) (v : Num A i) (q : Num A a) :
    Num A (fun t => block s (D t) (r t) (i t) (a t)) :=
  v.tab (raised_num s d.up u.up v.up q.up (Num.norm (V.last A)))

theorem block_graph : Fun s (fun d q => block s d (lo q) (lo (hi q)) (hi (hi q))) := by
  let f := fun d q => raised s d (lo (lo q)) (lo (hi (lo q))) (hi (hi (lo q))) (hi q)
  have df : Internal f := fun d q => raised_num s d q.lo.lo q.lo.hi.lo q.lo.hi.hi q.hi
  have g := Graph.pull (raised_graph s) (g:=fun q => cp (lo (lo q)) (cp (lo (hi (lo q))) (cp (hi (hi (lo q))) (hi q))))
    (fun q => q.lo.lo.cp (q.lo.hi.lo.cp (q.lo.hi.hi.cp q.hi)))
  have fg : Fun s f := Presented.congr g (fun _ _ _ => by simp only [f,lo_cp,hi_cp])
  have v := tab_graph (n:=fun q => lo (hi q)) (fun q => q.hi.lo) df fg
  exact Presented.congr v (fun _ _ _ => by simp only [block,f,lo_cp,hi_cp])

theorem block_exact (hr : Lim s r) (hd : M.mem d s.P.X) (i q : N M) :
    block s d r i q = prefixBlock s.P s.L s.W s.B s.C s.E d r i q i :=
  IU4101RankLabelledDemands.tab_congr_inside
    (f:=raised s d r i q)
    (g:=fun j => nameOf s.P s.B s.C s.E d (rungIndex s.P s.L r i)
      (liftedDigit s.P s.L s.W s.B s.C s.E d r i q j))
    (fun j => raised_num s (V.const d) (Num.const r) (Num.const i) (Num.const q) j)
    (fun j => name_code s.P s.B s.C s.E (V.const d) (Num.const (rungIndex s.P s.L r i))
      (lifted_digit_code s.P s.L s.W s.B s.C s.E (V.const d) (Num.const r) (Num.const i) (Num.const q) j))
    (fun _ lt => raised_exact s hr hd lt q)

def symbols (s : Setting M) (d : M.obj) (r w j : N M) := decode s d r (look w j)

theorem symbols_graph : Fun s (fun d q => symbols s d (lo q) (lo (hi q)) (hi (hi q))) := by
  have g := Graph.pull (decode_graph s) (g:=fun q => cp (lo q) (look (lo (hi q)) (hi (hi q))))
    (fun q => q.lo.cp (q.hi.lo.look q.hi.hi))
  exact Presented.congr g (fun _ _ _ => by simp only [symbols,lo_cp,hi_cp])

theorem symbols_exact (hr : Lim s r) (d : M.obj) {w : N M} (hj : j < lo w) :
    symbols s d r w j =
      readName s.P s.B s.C s.E d r (read M (wordAt s.P s.B s.C s.E d r w) j.v) := by
  rw [symbols,decode,ite_eq_left hr.1,(word_at_spec _ _ _ _ _ _ _).2 _ hj,asN_v]

def marks (s : Setting M) (d : M.obj) (r w : N M) :=
  tab (lo w) (fun j => tag (symbols s d r w j))

theorem marks_graph : Fun s (fun d q => marks s d (lo q) (hi q)) := by
  let f := fun d q => tag (symbols s d (lo (lo q)) (hi (lo q)) (hi q))
  have df : Internal f := fun d q => tag_code (decode_num s d q.lo.lo (q.lo.hi.look q.hi))
  have g := Graph.pull (symbols_graph s) (g:=fun q => cp (lo (lo q)) (cp (hi (lo q)) (hi q)))
    (fun q => q.lo.lo.cp (q.lo.hi.cp q.hi))
  have fg : Fun s f := Presented.congr (map g tag (fun q => tag_code q))
    (fun _ _ _ => by simp only [f,lo_cp,hi_cp])
  have v := tab_graph (n:=fun q => lo (hi q)) (fun q => q.hi.lo) df fg
  exact Presented.congr v (fun _ _ _ => by simp only [marks,f,lo_cp,hi_cp])

theorem marks_exact (hr : Lim s r) (d : M.obj) (w : N M) :
    marks s d r w = tags s.P s.B s.C s.E d r (lo w) (wordAt s.P s.B s.C s.E d r w) := by
  unfold marks tags
  apply IU4101RankLabelledDemands.tab_congr_inside
  · exact fun j => tag_code (decode_num s (V.const d) (Num.const r) ((Num.const w).look j))
  · exact fun j => tag_code (read_name_code s.P s.B s.C s.E (V.const d) (Num.const r)
      ((V.const (wordAt s.P s.B s.C s.E d r w)).rd j.v))
  exact fun _ hj => congrArg tag (symbols_exact s hr d hj)

end IU4101Chart
