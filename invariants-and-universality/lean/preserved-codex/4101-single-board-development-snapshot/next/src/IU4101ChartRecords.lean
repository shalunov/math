import IU4101ChartWords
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

theorem triple_table (s : Setting M) {u a b : N M → N M} (du : MapCode u) (da : MapCode a) (db : MapCode b) :
    Test s (fun d q => Ready s (u q) ∧
      M.ordered (lo (a q)).v (triplesAt s.P s.B s.C s.E d (beforeRank s.P (u q)) (u q) (a q)) =
      M.ordered (lo (b q)).v (triplesAt s.P s.B s.C s.E d (beforeRank s.P (u q)) (u q) (b q))) := by
  let Q (d : M.obj) (q j : N M) :=
    tripleAt s.P s.B s.C s.E d (beforeRank s.P (u q)) (u q) (look (a q) j) =
    tripleAt s.P s.B s.C s.E d (beforeRank s.P (u q)) (u q) (look (b q) j)
  have bits := triple s (u:=fun q => u (lo q)) (a:=fun q => look (a (lo q)) (hi q))
    (b:=fun q => look (b (lo q)) (hi q))
    (fun q => du q.lo) (fun q => (da q.lo).look q.hi) (fun q => (db q.lo).look q.hi)
  have all := allUnder (s:=s) (G:=fun q => Ready s (u q)) (Q:=Q)
    (fun q => ready_code s (du q)) (R:=fun q j => j < lo (a q)) (fun q j => j.lt (da q).lo) bits
  have len := Presented.static s.P s.basis (B:=fun q => lo (a q) = lo (b q))
    (fun q => (da q).lo.eq (db q).lo)
  refine (all.and len).congr (fun d _ q => ?_)
  let readT := triples_read s.P s.B s.C s.E d (beforeRank s.P (u q)) (u q)
  rw [IU4101ParentedValueBank.ordered_eq]
  constructor
  · rintro ⟨⟨ar,run⟩,l⟩
    refine ⟨ar,congrArg N.v l,?_⟩
    apply IU311Internal.On.ext (l ▸ (readT (a q)).1) (readT (b q)).1
    intro i hi'
    let k := (⟨i,IU311Internal.bounded_nat (lo (b q)) i hi'⟩ : N M)
    have ka : k < lo (a q) := l.symm ▸ (show k < lo (b q) from hi')
    rw [(readT (a q)).2 i ka,(readT (b q)).2 i hi',show asN M i = k from asN_v k]
    exact run k ka
  rintro ⟨ar,eq,e⟩
  have l := N.ext eq
  refine ⟨⟨ar,?_⟩,l⟩
  intro j jh
  have w := congrArg (fun f => read M f j.v) e
  rw [(readT (a q)).2 j.v jh,(readT (b q)).2 j.v (l ▸ jh),asN_v] at w
  exact w

def value (s : Setting M) (d : M.obj) (r a : N M) :=
  recordAt s.P s.B s.C s.E d (beforeRank s.P r) r a

theorem record (s : Setting M) {u a b : N M → N M} (du : MapCode u) (da : MapCode a) (db : MapCode b) :
    Test s (fun d q => Ready s (u q) ∧ value s d (u q) (a q) = value s d (u q) (b q)) := by
  have table := triple_table s du (a:=fun q => hi (hi (a q))) (b:=fun q => hi (hi (b q)))
    (fun q => (da q).hi.hi) (fun q => (db q).hi.hi)
  have row := word s du (a:=fun q => lo (hi (a q))) (b:=fun q => lo (hi (b q)))
    (fun q => (da q).hi.lo) (fun q => (db q).hi.lo)
  have tag := Presented.static s.P s.basis (B:=fun q => lo (a q) = lo (b q))
    (fun q => (da q).lo.eq (db q).lo)
  refine ((table.and row).and tag).congr (fun d _ q => ?_)
  rw [value,value,recordAt,recordAt]
  simp only [IU4101ParentedValueBank.ordered_eq]
  exact ⟨fun x => ⟨x.1.1.1,congrArg N.v x.2,x.1.2.2,x.1.1.2⟩,
    fun x => ⟨⟨⟨x.1,x.2.2.2⟩,x.1.2,x.2.2.1⟩,N.ext x.2.1⟩⟩

def good (s : Setting M) (d : M.obj) (r a : N M) :=
  Valid s.P s.B s.C s.E d (beforeRank s.P r) a

theorem valid (s : Setting M) {u a : N M → N M} (du : MapCode u) (da : MapCode a) :
    Test s (fun d q => Ready s (u q) ∧ good s d (u q) (a q)) := by
  let row := fun q => hi (hi (a q))
  let key := fun z i => lo (look (row z) i)
  let p := fun x => beforeRank s.P (u x)
  have sym := symbol s (u:=fun q => p (lo q)) (a:=fun q => key (lo q) (lo (hi q)))
    (b:=fun q => key (lo q) (hi (hi q)))
    (fun q => before_rank_code s.P (du q.lo))
    (fun q => ((da q.lo).hi.hi.look q.hi.lo).lo)
    (fun q => ((da q.lo).hi.hi.look q.hi.hi).lo)
  have no := sym.neg.all_where (Rel:=fun z q => z = lo q ∧ lo (hi q) < lo (row z) ∧
    hi (hi q) < lo (row z) ∧ lo (hi q) ≠ hi (hi q)) (fun z q => (z.eq q.lo).and
      ((q.hi.lo.lt (da z).hi.hi.lo).and ((q.hi.hi.lt (da z).hi.hi.lo).and (q.hi.lo.eq q.hi.hi).neg)))
  apply select (s:=s) (G:=fun q => Ready s (u q)) (fun q => ready_code s (du q)) no
  intro d _ v hv
  constructor
  · intro run i j il jl ne e
    have f := run (cp v (cp i j)) (by simp only [lo_cp,hi_cp]; exact ⟨trivial,il,jl,ne⟩)
    simp only [lo_cp,hi_cp] at f
    exact f ⟨hv.1,e⟩
  rintro run q ⟨rfl,il,jl,ne⟩ ⟨_,e⟩
  exact run _ _ il jl ne e

end IU4101Chart
