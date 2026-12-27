import IU891TimedGraphs

/-! Turn a history strategy into the actual internal map of full scripts.
    The first response uses the strict past, the second also uses the
    opponent's move at the current index. -/
open IU823FO IU881 Classical
open IU.SmallTests (OP Get MapTo PowerOf ProductOf AgreeBefore SameAt FirstStrategy SecondStrategy)
noncomputable section
namespace IU891.Timed
universe u
attribute [local instance] structureOf
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4800
variable {M : Model.{u}}

variable {s : Fn M} {r x y a b : M.obj}

def responses (first : Bool) (r : M.obj) (s : Fn M) :=
  graphOn M r (fun x => graphOf (answer first s (val M x)))

theorem responses_map (first : Bool) (hs : Inside s) (hr : PowerOf r M.omega M.omega) :
    MapTo (responses first r s) r r := by
  apply map_iff.mpr
  apply maps_graph (answerV first hs (FnV.rd (V.root M))).graph
  intro t _
  exact (hr _).mpr (graph_map (answer_inside first hs (fnVal M t)).graph)

theorem responses_get {first : Bool} (hs : Inside s) (hr : PowerOf r M.omega M.omega)
    (e : Get (responses first r s) x a) :
    Graph (val M x) x ∧ Graph (answer first s (val M x)) a := by
  have m := responses_map first hs hr
  have hx : M.mem x r := m.1.domain e
  have k := rd_graph (answerV first hs (FnV.rd (V.root M))).graph hx
  have eq := (get_read m.1 e).symm.trans k
  rw [eq]
  exact ⟨map_graph ((hr x).mp hx),(answer_inside first hs (fnVal M x)).graph⟩

theorem agree_past {first : Bool} (hs : Inside s) (hr : PowerOf r M.omega M.omega)
    (e : Get (responses first r s) x a) (f : Get (responses first r s) y b)
    (i : N M) (h : AgreeBefore x y i.v) :
    past first s (val M x) i = past first s (val M y) i := by
  apply past_agree first hs (fnVal _ _) (fnVal _ _)
  intro j hj
  exact (same_iff (responses_get hs hr e).1 (responses_get hs hr f).1 j).mp (h _ hj)

theorem first_strategy (hs : Inside s) (hr : PowerOf r M.omega M.omega) :
    FirstStrategy (responses true r s) r M.omega := by
  refine ⟨responses_map true hs hr,?_⟩
  intro u v w t i e f hi he
  let n : N M := ⟨i,hi⟩
  apply (same_iff (responses_get hs hr e).2 (responses_get hs hr f).2 n).mpr
  change s (cp n (past true s (val M u) n)) = s (cp n (past true s (val M v) n))
  rw [agree_past hs hr e f n he]

theorem second_strategy (hs : Inside s) (hr : PowerOf r M.omega M.omega) :
    SecondStrategy (responses false r s) r M.omega := by
  refine ⟨responses_map false hs hr,?_⟩
  intro u v w t i e f hi he hn
  let n : N M := ⟨i,hi⟩
  obtain ⟨gu,gw⟩ := responses_get hs hr e
  obtain ⟨gv,gt⟩ := responses_get hs hr f
  apply (same_iff gw gt n).mpr
  change s (cp (cp n (past false s (val M u) n)) (val M u n)) =
         s (cp (cp n (past false s (val M v) n)) (val M v n))
  rw [agree_past hs hr e f n he,(same_iff gu gv n).mp hn]

theorem timed_ad (M : Model.{u}) (ad : IU823FO.AD M) :
    @IU.SmallTests.AD M.obj (structureOf M) M.omega := by
  intro R P W hR hP hW
  rcases ad W (payoff_typed hR hP hW) with ⟨s,hs,win⟩|⟨s,hs,win⟩
  · left
    refine ⟨_,first_strategy hs hR,?_⟩
    intro y x e
    obtain ⟨hy,hx⟩ := responses_get hs hR e
    apply (payoff_iff hx hy).mp
    apply (win _ _ ⟨_,hx⟩ ⟨_,hy⟩ ?_).mpr trivial
    intro i
    rw [ite_true]
    exact first_obeys hs (fnVal M y) i
  · right
    refine ⟨_,second_strategy hs hR,?_⟩
    intro x y e q
    obtain ⟨hx,hy⟩ := responses_get hs hR e
    apply (win _ _ ⟨_,hx⟩ ⟨_,hy⟩ ?_).mp ((payoff_iff hx hy).mpr q)
    intro i
    rw [ite_false]
    exact second_obeys hs (fnVal M x) i

end IU891.Timed
