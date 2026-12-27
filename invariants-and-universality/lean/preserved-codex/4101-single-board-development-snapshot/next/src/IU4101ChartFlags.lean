import IU4101LockTerminal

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

/-- Extra predicates are observations only. Their columns record
prepared raw bits and the index zero is a fixed true entry. -/
def probe (d : M.obj) (q : N M) :=
  active s.P (lo q) ∧ IU4102.row s.P.O (readLeaf s.P q).v (read M h.F d)

def flag (d : M.obj) (i : N M) := i = 0 ∨ probe s h d (pred i)
def lamp (d : M.obj) (i : N M) : N M := if flag s h d i then 1 else 0
def strip (d : M.obj) := graphSet M.omega (fun i => (lamp s h d (asN M i)).v)
def columns := graphSet s.P.X (fun d => graphSet s.P.a (fun _ => strip s h d))
def diagonal := graphSet s.P.a (fun _ => graphSet M.omega id)

def pane : Context M := ⟨s.P,s.L,s.W,s.R,columns s h,diagonal s,h.F,h.U⟩

theorem lamp_code {d : Γ → M.obj} {i : Γ → N M} (dd : V A d) (di : Num A i) :
    Num A (fun t => lamp s h (d t) (i t)) := by
  have df : D A (fun t => flag s h (d t) (i t)) :=
     ((di.eq (Num.const 0)).or ((active_code s.P di.pred.lo).and
    (IU4101RawNameCircuit.row_code (V.const s.P.O) ((V.const h.F).rd dd) (leaf_code s.P di.pred))))
  exact Num.cond df (Num.const 1) (Num.const 0)

theorem strip_code {d : Γ → M.obj} (dd : V A d) : V A (fun t => strip s h (d t)) :=
  graphSet_code (V.const _) (lamp_code s h dd.up (Num.norm (V.last A))).v

theorem projection (hd : M.mem d s.P.X) (ar : active s.P r) (k : N M) :
    evaluated (columns s h) (rank s.P.I r) d k = (lamp s h d k).v := by
  obtain ⟨g₁,e₁⟩ := built_graph s.P.X (P:=fun _ => True)
    (graphSet_code (f:=fun d _ => strip s h d) (V.const s.P.a) (strip_code s h (V.root M).up)) (fun _ _ => trivial)
  obtain ⟨g₂,e₂⟩ := built_graph s.P.a (P:=fun _ => True)
    (V.const (strip s h d)) (fun _ _ => trivial)
  obtain ⟨g₃,e₃⟩ := built_graph M.omega (P:=IU4102.el M.omega)
    (lamp_code s h (V.const d) (Num.norm (V.root M))).v (fun j _ => (lamp s h d (asN M j)).ok)
  have p₁ : read M (columns s h) d = graphSet s.P.a (fun _ => strip s h d) :=
    read_old g₁ ((e₁ _ _).mpr ⟨hd,rfl⟩)
  have p₂ : read M (graphSet s.P.a (fun _ => strip s h d)) (rank s.P.I r) = strip s h d :=
    read_old g₂ ((e₂ _ _).mpr ⟨active_mem ar,rfl⟩)
  rw [evaluated,p₁,p₂]
  exact read_old g₃ ((e₃ _ _).mpr ⟨k.ok,by rw [asN_v]⟩)

theorem diagonal_eq (ar : active s.P r) (k l : N M) :
    IU4102.rel (diagonal s) (rank s.P.I r) k.v l.v ↔ k = l := by
  obtain ⟨_,e⟩ := built_graph s.P.a (P:=fun _ => True) (V.const (graphSet M.omega id)) (fun _ _ => trivial)
  have inner := (built_graph M.omega (P:=fun _ => True) (V.root M) (fun _ _ => trivial)).2
  constructor
  · rintro ⟨f,p,g⟩
    obtain ⟨_,rfl⟩ := (e _ _).mp p
    exact N.ext ((inner _ _).mp g).2.symm
  · rintro rfl
    exact ⟨_,(e _ _).mpr ⟨active_mem ar,rfl⟩,(inner _ _).mpr ⟨k.ok,rfl⟩⟩

theorem probe_exact (hd : M.mem d s.P.X) (q : N M) :
    query s.P (columns s h) (diagonal s) d q ↔ active s.P (lo q) ∧
      (flag s h d (lo (hi q)) ↔ flag s h d (hi (hi q))) := by
  by_cases ar : active s.P (lo q)
  · rw [query,Eqv,projection s h hd ar,projection s h hd ar,diagonal_eq s ar]
    unfold lamp
    by_cases l : flag s h d (lo (hi q)) <;> by_cases m : flag s h d (hi (hi q)) <;>
      simp only [l,m,ite_true,ite_false,iff_true,iff_false,not_true,IU823FO.nz,
        Ne.symm IU823FO.nz]
  · simp only [query,ar,false_and]

end IU4101Chart
