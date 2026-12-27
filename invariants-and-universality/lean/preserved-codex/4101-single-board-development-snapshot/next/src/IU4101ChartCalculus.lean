import IU4101ChartRows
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

abbrev Test (s : Setting M) := Presented s.R s.P.X
abbrev Fun (s : Setting M) := Graph s.R s.P.X

variable {s : Setting M}

theorem compose {f : M.obj → N M → N M} {P : M.obj → N M → Prop}
    (g : Fun s f) (h : Test s P) : Test s (fun d q => P d (f d q)) := by
  refine ((Presented.and g (h.pull (f:=hi) (fun x => x.hi))).exists_where
    (Rel:=fun q t => lo t = q) (fun q t => t.lo.eq q)).congr (fun d _ q => ?_)
  constructor
  · rintro ⟨t,rfl,e,y⟩
    rwa [← e]
  intro z
  exact ⟨cp q (f d q),lo_cp _ _,by simp only [hi_cp,lo_cp],by rwa [hi_cp]⟩

theorem masked {f : M.obj → N M → N M} {P : M.obj → N M → Prop}
    (h : Fun s f) (g : Test s P) :
    Test s (fun d q => P d (lo q) ∧ hi q = f d (lo q)) :=
  (g.pull (f:=lo) (fun q => q.lo)).and h

theorem binary {f g : M.obj → N M → N M} (hf : Fun s f) (hg : Fun s g)
    (a : N M → N M → N M)
    (code : ∀ {Γ : Type _} {A : Ctx M Γ} {i j : Γ → N M}, Num A i → Num A j → Num A (fun t => a (i t) (j t))) :
    Fun s (fun d q => a (f d q) (g d q)) := by
  have e := (Graph.pair s.P s.basis hf hg).after
    (static s.P s.basis (f:=fun q => a (lo q) (hi q)) (fun q => code q.lo q.hi))
  exact Presented.congr e (fun _ _ _ => by simp only [lo_cp,hi_cp])

theorem allAux {Q : M.obj → N M → N M → Prop} {R : N M → N M → Prop} (r : NumRel R)
    (g : Test s (fun d q => Q d (lo q) (hi q))) :
    Test s (fun d p => ∀ j : N M, R p j → Q d p j) := by
  refine (g.all_where (Rel:=fun p j => lo j = p ∧ R p (hi j))
    (fun p j => (j.lo.eq p).and (r p j.hi))).congr (fun d _ p => ?_)
  constructor
  · intro h j hj
    simpa only [lo_cp,hi_cp] using h (cp p j) ⟨lo_cp _ _,by rwa [hi_cp]⟩
  rintro h j ⟨rfl,hj⟩
  exact h _ hj

theorem chooseAux {Q : M.obj → N M → N M → Prop}
    (g : Test s (fun d q => Q d (lo q) (hi q)))
    (dc : ∀ d q, D (base M) (fun i => Q d q (asN M i))) :
    Fun s (fun d q => pick 0 (TraceP.Least (Q d q))) := by
  refine (actual_choice s.P s.basis g).congr (fun d _ q => ?_)
  simp only [lo_cp,hi_cp]
  exact choice_iff (dc d (lo q)) _

theorem next_graph {F : M.obj → N M → M.obj}
    (g : Test s (fun d q => M.mem (hi q).v (F d (lo q)))) :
    Fun s (fun d q => pick 0 (TraceP.Least (fun j : N M =>
      hi q ≤ j ∧ M.mem j.v (F d (lo q))))) := by
  have a := Presented.static s.P s.basis (B:=fun j => hi (lo j) ≤ hi j) (fun j => j.lo.hi.le j.hi)
  have b := g.pull (f:=fun j => cp (lo (lo j)) (hi j)) (fun j => j.lo.lo.cp j.hi)
  apply chooseAux (Q:=fun d q j => hi q ≤ j ∧ M.mem j.v (F d (lo q)))
  · exact (a.and b).congr (fun _ _ _ => by simp only [lo_cp,hi_cp])
  intro _ _
  let j := Num.norm (V.root M)
  exact ((Num.const _).le j).and (j.v.mem (V.const _))

theorem enum_graph {F : M.obj → N M → M.obj}
    (g : Test s (fun d q => M.mem (hi q).v (F d (lo q)))) :
    Fun s (fun d q => IU4101InternalEnumeration.enum (F d (lo q)) (hi q)) := by
  have a := next_graph (s:=s) g
  have start := Presented.pull a (f:=fun q => cp (cp (lo q) 0) (hi q)) (fun j => (j.lo.cp (Num.const 0)).cp j.hi)
  have step := Presented.pull a (f:=fun q => cp (cp (lo q) (S (lo (hi (hi q))))) (hi (hi (hi q))))
    (fun j => (j.lo.cp j.hi.hi.lo.s).cp j.hi.hi.hi)
  have run := (trace_projection s.P s.basis start step).pull (f:=fun q => cp (lo (lo q)) (cp (hi (lo q)) (hi q)))
    (fun j => j.lo.lo.cp (j.lo.hi.cp j.hi))
  refine run.congr (fun d _ q => ?_)
  simp only [lo_cp,hi_cp]
  let bank := F d (lo (lo q))
  let seek := fun i : N M => pick 0 (TraceP.Least (fun j : N M => i ≤ j ∧ M.mem j.v bank))
  change _ ↔ hi q = iter (seek 0) (fun _ k => seek (S k)) (hi (lo q))
  apply trace_correct
  · intro Γ A i j _ dj
    apply Num.pick
    let v := Num.norm (V.last A)
    let w := Num.norm (V.last A.up)
    exact ((dj.s.up.le v).and (v.v.mem (V.const bank))).and (D.allN
      ((w.lt v.up).imp ((dj.s.up.up.le w).and (w.v.mem (V.const bank))).neg))
  · intro i
    simp only [lo_cp,hi_cp]
    exact Iff.rfl
  intro i k l
  simp only [sequenceIndex,lo_cp,hi_cp]
  exact Iff.rfl

end IU4101Chart
