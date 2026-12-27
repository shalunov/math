import RevealGraphs
/-! On a Borel core the least-cut index graph itself has Borel sections
when the predictor is internally Borel. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IURevealed
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4200000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {x y z : Γ → Real M} {f g : Γ → M.obj}
variable {P G B : M.obj} {C : Real M} {m d r : N M}

open IU823FO.Machine (Smallest)

def BorelIndex (M : Model.{u}) (I : M.obj) :=
  ∀ i a : N M, Event M (fun x => M.mem (M.ordered (mark x i) a.v) I)

theorem least_event (g : Borel G C) (p : BorelPredictor P m r d) (i k : N M) :
    Event M (fun x => Smallest (Tail P r d x (obs G x) i) k) := by
  apply Event.and (tail_event g p i k)
  apply inter_event (F:=fun j x => j < k → ¬Tail P r d x (obs G x) i j)
  · exact fun j x => (j.lt (Num.const k)).imp
      (tailD _ _ _ x (obsV _ x) (Num.const _) j).neg
  intro j
  by_cases l : j < k
  · exact (tail_event g p i j).neg.congr fun _ => (imp_iff_right l).symm
  exact (event_const M True).congr fun _ => iff_of_true trivial (fun e => (l e).elim)

theorem code_event (g : Borel G C) (p : BorelPredictor P m r d) (i a : N M) :
    Event M (fun x => ∃ k, Smallest (Tail P r d x (obs G x) i) k ∧
      a = cp i (cp k (priorWord r d x k))) := by
  let F := fun k x => Smallest (Tail P r d x (obs G x) i) k ∧
    a = cp i (cp k (priorWord r d x k))
  have v : Tests M F := by
    intro Δ A j x k t
    refine D.and (D.and (tailD _ _ _ t (obsV G t) (Num.const i) k) ?_)
      ((Num.const a).eq ((Num.const i).cp (k.cp (prefixD _ _ t k))))
    apply D.allN
    let n := Num.norm (V.last A)
    exact (n.lt k.up).imp (tailD _ _ _ t.up (obsV _ t.up) (Num.const i) n).neg
  apply union_event v
  intro k
  apply Event.and (least_event g p i k)
  refine local_event ?_ (depth r d k) ?_
  · exact fun t => (Num.const a).eq
      ((Num.const i).cp ((Num.const k).cp (prefixD r d t (Num.const k))))
  intro x y e h
  exact h.trans (congrArg (fun w => cp i (cp k w)) (cyl_eq e))

theorem index_borel {I R W : M.obj} (g : Borel G C) (p : BorelPredictor P m r d)
    (b : Core B m) (u : ExactOn G B P r d) (t : Tables G B P r d I R W) :
    BorelIndex M I := by
  intro i a
  apply ((b.2 i).and (code_event g p i a)).congr
  intro x
  rw [t.index_at g (obs_rel g x)]
  constructor
  · rintro ⟨l,k,s,q⟩
    have v := s.eq (least_cutoff (u _ _ _ l (obs_rel g x)))
    rw [v] at q
    exact ⟨l,congrArg N.v q⟩
  rintro ⟨l,q⟩
  exact ⟨l,_,least_cutoff (u _ _ _ l (obs_rel g x)),N.ext q⟩
end IURevealed
