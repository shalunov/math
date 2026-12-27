import IU4101ChartCalculus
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
theorem select {G : N M → Prop} {P Q : M.obj → N M → Prop} (dc : TestCode G)
    (a : Test s P) (e : ∀ d, M.mem d s.P.X → ∀ q, G q → (P d q ↔ Q d q)) :
    Test s (fun d q => G q ∧ Q d q) :=
  ((Presented.static s.P s.basis dc).and a).congr (fun d hd q => and_congr_right (e d hd q))

theorem allUnder {G : N M → Prop} {Q : M.obj → N M → N M → Prop}
    (dc : TestCode G) {R : N M → N M → Prop} (r : NumRel R)
    (g : Test s (fun d q => G (lo q) ∧ Q d (lo q) (hi q))) :
    Test s (fun d p => G p ∧ ∀ j : N M, R p j → Q d p j) := by
  have c := allAux (s:=s) (Q:=fun d i j => G i ∧ Q d i j) r g
  exact select dc c (fun _ _ _ hg =>
    ⟨fun a j h => (a _ h).2,fun a j h => ⟨hg,a _ h⟩⟩)

theorem bothUnder {G : N M → Prop} {P Q : M.obj → N M → Prop}
    (a : Test s (fun d q => G q ∧ P d q)) (b : Test s (fun d q => G q ∧ Q d q)) :
    Test s (fun d q => G q ∧ P d q ∧ Q d q) :=
  (a.and b).congr (fun _ _ _ => ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩)

theorem symbol (s : Setting M) {u a b : N M → N M} (du : MapCode u) (da : MapCode a) (db : MapCode b) :
    Test s (fun d q => active s.P (u q) ∧
      symbolAt s.P s.B s.C s.E d (u q) (a q) = symbolAt s.P s.B s.C s.E d (u q) (b q)) := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  have g := alphabet_eq_borel s.basis diag s.tower s.trees.ladders s.trees.height
  exact (g.pull (f:=fun q => cp (u q) (cp (a q) (b q))) (fun q => (du q).cp ((da q).cp (db q)))).congr
    (fun _ _ _ => by simp only [AlphabetEq,lo_cp,hi_cp])

theorem word (s : Setting M) {u a b : N M → N M} (du : MapCode u) (da : MapCode a) (db : MapCode b) :
    Test s (fun d q => active s.P (u q) ∧
      IU4101OrdinalWords.entry s.P s.B s.C s.E d (u q) (a q) =
      IU4101OrdinalWords.entry s.P s.B s.C s.E d (u q) (b q)) := by
  let Q (d : M.obj) (q j : N M) := symbolAt s.P s.B s.C s.E d (u q) (look (a q) j) =
    symbolAt s.P s.B s.C s.E d (u q) (look (b q) j)
  have ks := symbol s (u:=fun q => u (lo q)) (a:=fun q => look (a (lo q)) (hi q))
    (b:=fun q => look (b (lo q)) (hi q))
    (fun q => du q.lo) (fun q => (da q.lo).look q.hi) (fun q => (db q.lo).look q.hi)
  have all := allUnder (s:=s) (G:=fun q => active s.P (u q)) (Q:=Q)
    (fun q => active_code s.P (du q)) (R:=fun q j => j < lo (a q)) (fun q j => j.lt (da q).lo) ks
  have len := Presented.static s.P s.basis (B:=fun q => lo (a q) = lo (b q))
    (fun q => (da q).lo.eq (db q).lo)
  refine (all.and len).congr (fun d _ q => ?_)
  exact ⟨fun f => ⟨f.1.1,IU4101Lock.same_entry ⟨f.2,f.1.2⟩⟩,fun f => by
    have e := IU4101Lock.cross_entry f.2
    exact ⟨⟨f.1,e.2⟩,e.1⟩⟩

def Ready (s : Setting M) (r : N M) := active s.P (beforeRank s.P r) ∧ active s.P r

theorem ready_code (s : Setting M) : TestCode (Ready s) :=
  fun c => (active_code s.P (before_rank_code s.P c)).and (active_code s.P c)

theorem triple (s : Setting M) {u a b : N M → N M} (du : MapCode u) (da : MapCode a) (db : MapCode b) :
    Test s (fun d q => Ready s (u q) ∧
      tripleAt s.P s.B s.C s.E d (beforeRank s.P (u q)) (u q) (a q) =
      tripleAt s.P s.B s.C s.E d (beforeRank s.P (u q)) (u q) (b q)) := by
  have key := symbol s (u:=fun q => beforeRank s.P (u q)) (a:=fun q => lo (a q)) (b:=fun q => lo (b q))
    (fun q => before_rank_code s.P (du q)) (fun q => (da q).lo) (fun q => (db q).lo)
  have row := word s du (a:=fun q => hi (hi (a q))) (b:=fun q => hi (hi (b q)))
    (fun q => (da q).hi.hi) (fun q => (db q).hi.hi)
  have tag := Presented.static s.P s.basis (B:=fun q => lo (hi (a q)) = lo (hi (b q)))
    (fun q => (da q).hi.lo.eq (db q).hi.lo)
  refine ((key.and row).and tag).congr (fun d _ q => ?_)
  simp only [tripleAt,keyAt,IU4101ParentedValueBank.ordered_eq,Ready]
  exact ⟨fun x => ⟨⟨x.1.1.1,x.1.2.1⟩,x.1.1.2,congrArg N.v x.2,x.1.2.2⟩,
    fun x => ⟨⟨⟨x.1.1,x.2.1⟩,x.1.2,x.2.2.2⟩,N.ext x.2.2.1⟩⟩

end IU4101Chart
