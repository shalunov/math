import IU4101ChartRawDigits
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


theorem prefix_exact (hr : Lim s r) (hd : M.mem d s.P.X) (k n : N M) :
    numericWord (prefixDigits s d r k n) = IU4101LimitLocation.word (rawPath (rank s.P.I r) d k) n := by
  have tr := raw_path_typed s.P (active_mem hr.1) hr.2 hd k
  have w := raw_word_spec tr n
  have a := numeric_word_spec (prefixDigits s d r k n)
  have len : lo (prefixDigits s d r k n) = S n := lo_tab _ _
  apply IU311Internal.On.ext (len ▸ a.1) w.1.1
  intro j hj
  let i : N M := ⟨j,IU311Internal.bounded_nat _ _ hj⟩
  have lt : i < lo (prefixDigits s d r k n) := len.symm ▸ hj
  have e := (a.2 i lt).trans (congrArg N.v (look_tab (a:=rawDigit s d r k)
    (graph_exists (raw_num s (V.const d) (Num.const r) (Num.const k) (Num.norm (V.root M)))) (n:=S n) hj))
  rw [rawDigit,ite_eq_left hr,num_back (IU4103.typed tr (legal_read_old tr i.ok)).2] at e
  exact e.trans (w.2 i hj).symm

def locate (s : Setting M) (d : M.obj) (r k j : N M) :=
  asN M (read M (wordBank s.W (rung s.L (rank s.P.I r) j)) (numericWord (prefixDigits s d r k j)))

theorem locate_num {D : Γ → M.obj} {v k j : Γ → N M} (d : V A D) (r : Num A v) (a : Num A k) (i : Num A j) :
    Num A (fun t => locate s (D t) (v t) (k t) (j t)) :=
  Num.norm ((word_bank_code s.W (((V.const s.L).rd (rank_code (V.const _) r)).rd i.v)).rd
    (numeric_word_code (i.s.tab (raw_num s d.up r.up a.up (Num.norm (V.last A))))))

theorem locate_graph : Fun s (fun d q => locate s d (lo q) (lo (hi q)) (hi (hi q))) := by
  let f := fun q : N M => asN M (read M (wordBank s.W
    (rung s.L (rank s.P.I (lo (lo q))) (hi (hi (lo q))))) (numericWord (hi q)))
  have df : MapCode f := fun q => Num.norm ((word_bank_code s.W
    (((V.const s.L).rd (rank_code (V.const _) q.lo.lo)).rd q.lo.hi.hi.v)).rd (numeric_word_code q.hi))
  have g := map (pair (static s.P s.basis (f:=id) (fun q => q)) (prefix_graph s)) f df
  exact Presented.congr g (fun _ _ _ => by simp only [locate,f,id,lo_cp,hi_cp])

def digitToken (s : Setting M) (r q j k : N M) :=
  let u := rungIndex s.P s.L r j
  if lo q = 0 then cp (single u) 0
  else if lo q = 1 then cp (single u) (S k)
  else if j = firstRung s.P s.L (lo (hi q)) r then liftName s.P (lo (hi q)) u (hi (hi q))
  else cp (single u) 0

theorem token_code {v q j k : Γ → N M} (r : Num A v) (a : Num A q) (i : Num A j) (b : Num A k) :
    Num A (fun t => digitToken s (v t) (q t) (j t) (k t)) :=
  let u := rung_index_code s.P s.L r i
  let v := (single_code u).cp (Num.const 0)
  Num.cond (a.lo.eq (Num.const 0)) v (Num.cond (a.lo.eq (Num.const 1)) ((single_code u).cp b.s)
    (Num.cond (i.eq (first_rung_code s.P s.L a.hi.lo r)) (lift_name_code s.P a.hi.lo u a.hi.hi) v))

def digitNumber (s : Setting M) (d : M.obj) (r q j : N M) := digitToken s r q j (locate s d r (hi q) j)

theorem token_exact (hr : Lim s r) (hd : M.mem d s.P.X) (q j : N M) :
    symbolAt s.P s.B s.C s.E d (rungIndex s.P s.L r j) (digitNumber s d r q j) =
      digitAt s.P s.L s.W s.B s.C s.E d r q j := by
  unfold digitNumber locate
  rw [prefix_exact s hr hd]
  dsimp only [digitToken,digitAt,IU4101LimitMarkerDigits.digit]
  split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))

end IU4101Chart
