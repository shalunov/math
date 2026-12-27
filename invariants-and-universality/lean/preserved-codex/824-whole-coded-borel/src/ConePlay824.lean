import ParamBoard824
import AlgLeast824
import IU8111Board
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000
set_option maxRecDepth 5500
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed IU824Pick
noncomputable section
namespace Brief824.Degree
universe u
variable {M : Model.{u}} (h : ZF M.toSets) {s : Fn M}

def opponentRun (side : Bool) (hs : Inside s) (b : Real M) : Plays M :=
  if side then (⟨runI s (bit b), runI_in hs (bitIn b)⟩, ⟨bit b, bitIn b⟩)
  else (⟨bit b, bitIn b⟩, ⟨runII s (bit b), runII_in hs (bitIn b)⟩)

theorem opponentRun_follows (side : Bool) (hs : Inside s) (b : Real M) :
    IU8111DC.follows (side = true) s (opponentRun side hs b) := by
  intro n
  cases side
  · rw [ite_eq_right Bool.false_ne_true]
    exact playsII hs (bitIn b) n
  · rw [ite_eq_left rfl]
    exact playsI hs (bitIn b) n

theorem opponentRun_degree (side : Bool) (hs : Inside s) (b : Real M)
    (u : TLe (IU823FO.code s) b) :
    degree (combined (opponentRun side hs b)) = degree b := by
  have c := codeRead hs u
  rw [degree_eq]
  cases side
  · change TLe (IU823FO.join (tape (bit b)) (tape (runII s (bit b)))) b ∧
      TLe b (IU823FO.join (tape (bit b)) (tape (runII s (bit b))))
    rw [tape_id]
    exact ⟨join_le (TLe.refl b) (tape_le (computeRunII c (Computes.self (bitIn b)))),join_l _ _⟩
  · change TLe (IU823FO.join (tape (runI s (bit b))) (tape (bit b))) b ∧
      TLe b (IU823FO.join (tape (runI s (bit b))) (tape (bit b)))
    rw [tape_id]
    exact ⟨join_le (tape_le (computeRunI c (Computes.self (bitIn b)))) (TLe.refl b),join_r _ _⟩

include h
theorem graph_affine :
    ∃ D, affine M.toSets true D ∧ ∀ i : N M, M.app D i.v = (ev i).v := by
  have a : Inside (fun i : N M => ev i) :=
    graph_exists ((Num.norm (V.root M)).add (Num.norm (V.root M)))
  let F := graphOf (fun i : N M => ev i)
  have e (i : N M) : M.app F i.v = (ev i).v := by
    apply h.application _ _ _ ((a.graph _).mpr ⟨i,rfl⟩)
    intro z u
    obtain ⟨j,v⟩ := (a.graph _).mp u
    obtain ⟨l,r⟩ := h.ordered_inj v
    obtain rfl := N.ext l
    exact r
  refine ⟨F,⟨⟨?_,?_⟩,?_,?_⟩,e⟩
  · intro z v
    obtain ⟨i,m⟩ := (a.graph _).mp v
    exact ⟨i.v,i.ok,(e i).symm ▸ m⟩
  · intro x ox
    let i : N M := ⟨x,ox⟩
    rw [show x = i.v from rfl,e i]
    exact ⟨(ev i).ok,(a.graph _).mpr ⟨i,rfl⟩⟩
  · exact (e 0).trans (congrArg N.v ev0)
  · intro x ox
    let i : N M := ⟨x,ox⟩
    change M.app F (S i).v = M.succ (M.succ (M.app F i.v))
    rw [e,e,evS]
    rfl

theorem binary_weave (a b : Real M) :
    ∃ D, affine M.toSets true D ∧ weave M.toSets D (binary a) (binary b) (binary (IU823FO.join a b)) := by
  obtain ⟨D,d,g⟩ := graph_affine h
  refine ⟨D,d,bit_graph_real h _,?_,?_⟩
  · intro x ox
    let i : N M := ⟨x,ox⟩
    rw [show x = i.v from rfl,g]
    exact (bit_graph_read h a i).trans ((congrArg N.v (join_spec a b i).1.symm).trans
      (bit_graph_read h _ (ev i)).symm)
  · intro x ox
    let i : N M := ⟨x,ox⟩
    rw [show x = i.v from rfl,g]
    exact (bit_graph_read h b i).trans ((congrArg N.v (join_spec a b i).2.symm).trans
      (bit_graph_read h _ (S (ev i))).symm)

theorem opponentRun_computes (side : Bool) (hs : Inside s) (b : Real M) :
    tle M.toSets (binary b) (binary (combined (opponentRun side hs b))) := by
  obtain ⟨D,d,w⟩ := binary_weave h (tape (opponentRun side hs b).1.val) (tape (opponentRun side hs b).2.val)
  obtain ⟨l,r⟩ := weave_projections h d w
  cases side
  · change tle M.toSets (binary (tape (bit b))) _ at l
    rw [tape_id] at l
    exact l
  · change tle M.toSets (binary (tape (bit b))) _ at r
    rw [tape_id] at r
    exact r

end Brief824.Degree
