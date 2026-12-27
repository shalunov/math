import IU4101CanonicalBottomMatches
import IU4101MatchingCertificate
import IU4101LookupBank

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101BottomBoard IU4101PhysicalTopology
open IU4101RawPayload IU4101CanonicalRawPoint IU4101CanonicalBottomBank IU4101CanonicalBottomMatches
open IU4101PhysicalEdgeRows IU4101OrdinalAlphabet IU4101MovedCoordinate IU4101BottomWords IU4101BottomRecords
open IU4101FiniteBasis IU4101RectangleGuard IU4101SingleMatching IU4101SingleTreeDock
open IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension IU4101ActualRankQueries
open IU4101MatchingCertificate IU4101LookupBank IU4102.Native Classical
noncomputable section
namespace IU4101OriginalBottomPins
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 150000000
set_option maxRecDepth 28000

def marked (P : RawPlan M) (z : M.obj) (w : N M) (i : M.obj) :=
  ∃ l : N M, i = (S l).v ∧ TargetUsed w (cp (rankIndex P z) l)

theorem marked_code (P : RawPlan M) (z : M.obj) {w : Γ → N M} {i : Γ → M.obj}
    (dw : Num A w) (di : V A i) :
    IU823FO.D A (fun t => marked P z (w t) (i t)) := by
  apply IU823FO.D.exN
  let l := Num.norm (V.last A)
  refine (di.up.eq l.s.v).and ?_
  apply IU823FO.D.exN
  exact meets_code dw.up.up (Num.norm (V.last A.up))
    ((Num.const (rankIndex P z)).cp l.up)

def markSet (P : RawPlan M) (z : M.obj) (w : N M) :=
  IU311Internal.cut M M.omega (marked P z w)

theorem mark_exact (P : RawPlan M) (z : M.obj) (w : N M) (i : M.obj) :
    M.mem i (markSet P z w) ↔ marked P z w i := by
  refine (IU311Internal.mem_cut _ (marked_code P z (Num.const w) (V.root M)) _).trans ?_
  exact ⟨And.right,fun h => ⟨by obtain ⟨l,rfl,_⟩ := h; exact (S l).ok,h⟩⟩

theorem finite_bottom_marks (P : RawPlan M) (z : M.obj) (w : N M) :
    IU311Internal.Small M (markSet P z w) ∧ M.sub (markSet P z w) M.omega ∧
      ¬ M.mem (0 : N M).v (markSet P z w) := by
  let f := fun j : N M => S (hi (hi (look w j)))
  have code : Inside f := graph_exists (((Num.const w).look (Num.norm (V.root M))).hi.hi.s)
  let cap := S (stack f (lo w))
  have bd : M.sub (markSet P z w) cap.v := by
    intro i im
    obtain ⟨l,rfl,a,j,jw,e⟩ := (mark_exact P z w i).mp im
    have b := stack_traces_bound code jw
    change (S (hi (hi (look w j)))) ≤ stack f (lo w) at b
    rw [e,hi_cp,hi_cp] at b
    exact llt b (next _)
  refine ⟨(IU311Internal.small_nat cap).subset bd,?_,?_⟩
  · intro i hi
    obtain ⟨l,rfl,_⟩ := (mark_exact P z w i).mp hi
    exact (S l).ok
  · intro h
    obtain ⟨l,e,_⟩ := (mark_exact P z w _).mp h
    exact sn l (N.ext e.symm)

/-- The marked payload section is produced directly from the
current actual finite matching and its temporary image. Each
target carries precisely its original canonical source payload;
these are distinct and in the chosen actual pool, with no
independent mark/finite-injection assumption. -/
theorem actual_bottom_pins {P : RawPlan M} {Pool K L W T B C E D z U v b : M.obj}
    (raw : IU311Internal.Raw M Pool K) (table : Real M)
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    (za : M.mem z P.a)
    (hx : M.mem (output P Pool L W T B C E D table) P.X) (vv : M.mem v P.X)
    (act : TreeAction M.omega P.a L W U)
    (move : MovedDiagram M.omega P.a L W U (output P Pool L W T B C E D table) v)
    (bb : IU311Internal.ArrayOn M M.omega b) (br : bottomRoster b = read M v z)
    {w : N M} (old : ClosedShape P L W w) (com : Completes P.a P.I U w) :
    let a := markSet P z w
    let p := IU311Internal.fixSlots M a b
    IU311Internal.Small M a ∧ M.sub a M.omega ∧ ¬ M.mem (0 : N M).v a ∧
      IU311Internal.ArrayOn M a p ∧ (∀ i, M.mem i a → IU311Internal.InPool M Pool (read M p i)) ∧
      IU311Internal.Injects M a p ∧ ∀ i, M.mem i a → read M b i = read M p i := by
  let a := markSet P z w
  let p := IU311Internal.fixSlots M a b
  obtain ⟨small,sub,z0⟩ := finite_bottom_marks P z w
  have x : IU311Internal.ArrayOn M a p := by
    obtain ⟨g,e⟩ := IU311Internal.tab_spec a ((V.const b).rd (V.root M))
    refine ⟨g,?_⟩
    intro i h
    rw [IU311Internal.read_fixed a b i h]
    exact bb.2 i (sub i h)
  have vr (i : M.obj) (h : M.mem i a) :
      ∃ k l : N M, i = (S l).v ∧ IU4102.rel U z k.v l.v ∧ read M p i = valueAt Pool z D k := by
    obtain ⟨l,eq,c,hit⟩ := (mark_exact P z w i).mp h
    let k := hi c
    have rmatch : lo c = rankIndex P z := (old.1.2.1 c _ hit).trans (lo_cp _ _)
    have ri : IU4102.val P.I z (lo c).v := by
      rw [rmatch]
      have e := (rank_index_actual za).2
      change IU4102.val P.I (rank P.I (rankIndex P z)) (rankIndex P z).v at e
      simpa only [(rank_index_actual za).1] using e
    have g := com c (cp (rankIndex P z) l) hit z za ri
    rw [hi_cp] at g
    refine ⟨k,l,eq,g,?_⟩
    rw [IU311Internal.read_fixed a b i h,eq]
    exact actual_old_bottom_value raw table trees zz allocated za hx vv act move bb br g
  refine ⟨small,sub,z0,?_,?_,?_,fun i h => (IU311Internal.read_fixed a b i h).symm⟩
  · exact x
  · intro i hi
    obtain ⟨k,_,_,_,e⟩ := vr i hi
    obtain ⟨m,n,u,_,_,h⟩ := ((exact_values raw).2 (read M p i)).mp ⟨k,e.symm⟩
    rw [h]
    exact payload_in_pool Pool m n u
  · intro i j hi hj e
    obtain ⟨k,l,ik,g,eik⟩ := vr i hi
    obtain ⟨s,t,jt,h,ejt⟩ := vr j hj
    rw [eik,ejt] at e
    have eq := (exact_values (z:=z) (D:=D) raw).1 _ _ e
    rw [eq] at g
    have s' : l = t := N.ext (act.single g h)
    rw [ik,jt,s']

end IU4101OriginalBottomPins
