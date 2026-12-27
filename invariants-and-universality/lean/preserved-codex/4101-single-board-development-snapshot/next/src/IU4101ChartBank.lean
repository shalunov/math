import IU4101ChartRecords
open IU4101NumericBorelTrace IU4101CanonicalUpperBorel IU4101InternalEnumeration IU4101FirstAlphabetBorel IU4101OrdinalWords
open IU4101OrdinalRecordRoster IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101LimitMarkerDigits IU4101LimitLocation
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


variable {s : Setting M}
theorem maskBank {G : N M → Prop} {F : M.obj → N M → M.obj}
    (_dc : TestCode G) (v : Test s (fun d q => G (lo q) ∧ M.mem (hi q).v (F d (lo q)))) :
    Fun s (fun d q => IU4101InternalEnumeration.enum (if G (lo q) then F d (lo q) else M.empty) (hi q)) := by
  apply enum_graph (F:=fun d r => if G r then F d r else M.empty)
  refine v.congr (fun _ _ q => ?_)
  by_cases e : G (lo q)
  · rw [ite_eq_left e,and_iff_right e]
  rw [ite_eq_right e]
  exact ⟨fun h => (e h.1).elim,fun h => (M.empty_spec _ h).elim⟩

def code (s : Setting M) (d : M.obj) (r j : N M) :=
  IU4101InternalEnumeration.enum (if Ready s r then firstIndices s.P s.B s.C s.E d (beforeRank s.P r) r else M.empty) j

theorem code_num (s : Setting M) {D : Γ → M.obj} {u i : Γ → N M} (d : V A D) (r : Num A u) (j : Num A i) :
    Num A (fun z => code s (D z) (u z) (i z)) :=
  enum_code (V.ite (ready_code s r)
    (first_indices_code s.P s.B s.C s.E d (before_rank_code s.P r) r) (V.const _)) j

theorem code_graph (s : Setting M) : Fun s (fun d q => code s d (lo q) (hi q)) := by
  have g := valid s (u:=lo) (a:=hi) (fun q => q.lo) (fun q => q.hi)
  have v := valid s (u:=fun t => lo (lo t)) (a:=hi) (fun q => q.lo.lo) (fun q => q.hi)
  have recs := record s (u:=fun t => lo (lo t)) (a:=hi) (b:=fun t => hi (lo t))
    (fun q => q.lo.lo) (fun q => q.hi) (fun q => q.lo.hi)
  have no := (v.and recs).neg.all_where (Rel:=fun q j => lo j = q ∧ hi j < hi q)
    (fun q j => (j.lo.eq q).and (j.hi.lt q.hi))
  apply maskBank (s:=s) (G:=Ready s) (F:=fun d r => firstIndices s.P s.B s.C s.E d (beforeRank s.P r) r) (ready_code s)
  refine (g.and no).congr (fun d _ q => ?_)
  rw [first_indices_read]
  constructor
  · rintro ⟨⟨hr,vg⟩,a⟩
    refine ⟨hr,vg,?_⟩
    intro j hj vj eq
    have h := a (cp q j) ⟨lo_cp _ _,by rwa [hi_cp]⟩
    simp only [lo_cp,hi_cp] at h
    exact h ⟨⟨hr,vj⟩,hr,eq⟩
  rintro ⟨hr,vg,a⟩
  refine ⟨⟨hr,vg⟩,?_⟩
  rintro j ⟨rfl,lt⟩ ⟨⟨_,vj⟩,_,eq⟩
  exact a _ lt vj eq

end IU4101Chart
