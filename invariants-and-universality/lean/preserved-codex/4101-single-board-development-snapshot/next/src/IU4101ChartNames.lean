import IU4101ChartAddress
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


theorem least_graph {s : Setting M} {G : N M → Prop} (dc : TestCode G)
    {Q : M.obj → N M → N M → Prop}
    (g : Test s (fun d q => G (lo q) ∧ Q d (lo q) (hi q)))
    (dq : ∀ d q, D (base M) (fun i => Q d q (asN M i))) :
    Fun s (fun d q => if G q then pick 0 (TraceP.Least (Q d q)) else 0) := by
  have a := chooseAux (s:=s) (Q:=fun d q i => G q ∧ Q d q i) g
    (fun d q => (dc (Num.const q)).and (dq d q))
  apply byGuard dc (f:=fun d q => pick 0 (TraceP.Least (Q d q)))
  apply select (G:=fun q => G (lo q)) (fun q => dc q.lo) a
  intro d _ q hg
  simp only [hg,true_and]

def normal (s : Setting M) (d : M.obj) (r a : N M) :=
  if active s.P r then nameOf s.P s.B s.C s.E d r (symbolAt s.P s.B s.C s.E d r a) else 0

theorem normal_num {D : Γ → M.obj} {r a : Γ → N M} (d : V A D) (i : Num A r) (j : Num A a) :
    Num A (fun t => normal s (D t) (r t) (a t)) :=
  Num.cond (active_code s.P i)
    (name_code s.P s.B s.C s.E d i (symbol_at_code s.P s.B s.C s.E d i j)) (Num.const _)

theorem normal_graph : Fun s (fun d q => normal s d (lo q) (hi q)) := by
  let Q := fun d q i => symbolAt s.P s.B s.C s.E d (lo q) (hi q) = symbolAt s.P s.B s.C s.E d (lo q) i
  apply least_graph (G:=fun q => active s.P (lo q)) (Q:=Q) (fun q => active_code s.P q.lo)
  · exact symbol s (u:=fun q => lo (lo q)) (a:=fun q => hi (lo q)) (b:=hi)
      (fun q => q.lo.lo) (fun q => q.lo.hi) (fun q => q.hi)
  intro d q
  exact (V.const _).eq (symbol_at_code s.P s.B s.C s.E (V.const d) (Num.const (lo q)) (Num.norm (V.root M)))

def glyph (s : Setting M) (r a : N M) :=
  if lo a = 0 then cp (single r) 0
  else if lo a = 1 then cp (single r) (S (hi a)) else markName s.P (lo (hi a)) r (hi (hi a))

theorem glyph_num {r a : Γ → N M} (i : Num A r) (j : Num A a) :
    Num A (fun t => glyph s (r t) (a t)) :=
  Num.cond (j.lo.eq (Num.const 0)) ((single_code i).cp (Num.const 0))
    (Num.cond (j.lo.eq (Num.const 1)) ((single_code i).cp j.hi.s)
      (mark_name_code s.P j.hi.lo i j.hi.hi))

theorem glyph_eq (d : M.obj) (r a : N M) :
    symbolAt s.P s.B s.C s.E d r (glyph s r a) = IU4101LimitAlphabet.letter s.P s.B s.C s.E d r a := by
  unfold glyph IU4101LimitAlphabet.letter
  split <;> first | rfl | (split <;> rfl)

def decode (s : Setting M) (d : M.obj) (r a : N M) :=
  if active s.P r then readName s.P s.B s.C s.E d r (symbolAt s.P s.B s.C s.E d r a) else 0

theorem decode_num {D : Γ → M.obj} {r a : Γ → N M} (d : V A D) (i : Num A r) (j : Num A a) :
    Num A (fun t => decode s (D t) (r t) (a t)) :=
  Num.cond (active_code s.P i)
    (read_name_code s.P s.B s.C s.E d i (symbol_at_code s.P s.B s.C s.E d i j)) (Num.const _)

theorem decode_graph : Fun s (fun d q => decode s d (lo q) (hi q)) := by
  let Q := fun d q i => IU4101LimitAlphabet.valid s.P (lo q) i ∧
    symbolAt s.P s.B s.C s.E d (lo q) (hi q) = IU4101LimitAlphabet.letter s.P s.B s.C s.E d (lo q) i
  apply least_graph (G:=fun q => active s.P (lo q)) (Q:=Q) (fun q => active_code s.P q.lo)
  · have v := Presented.static s.P s.basis (B:=fun q => IU4101LimitAlphabet.valid s.P (lo (lo q)) (hi q))
      (fun q => IU4101LimitAlphabet.valid_code s.P q.lo.lo q.hi)
    have p := symbol s (u:=fun q => lo (lo q)) (a:=fun q => hi (lo q)) (b:=fun q => glyph s (lo (lo q)) (hi q))
      (fun q => q.lo.lo) (fun q => q.lo.hi) (fun q => glyph_num s q.lo.lo q.hi)
    refine (p.and v).congr (fun d _ q => ?_)
    rw [glyph_eq]
    exact ⟨fun a => ⟨a.1.1,a.2,a.1.2⟩,fun b => ⟨⟨b.1,b.2.2⟩,b.2.1⟩⟩
  intro d q
  let i := Num.norm (V.root M)
  exact (IU4101LimitAlphabet.valid_code s.P (Num.const (lo q)) i).and
    ((V.const _).eq (IU4101LimitAlphabet.letter_code s.P s.B s.C s.E (V.const d) (Num.const (lo q)) i))

end IU4101Chart
