import Degree824
import J821Readout
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU823FO IU821FO
namespace Brief824.Degree
universe u
variable {M : Model.{u}} (h : ZF M.toSets)

noncomputable def streamReal (M : Model.{u}) (x : M.obj) : Real M := tape (val M x)

theorem streamRealD {Γ : Type u} {A : Ctx M Γ} {x : Γ → M.obj} (a : V A x) :
    RV A (fun t => streamReal M (x t)) := (FnV.rd a).tape

include h
theorem streamReal_map {x k : M.obj} (m : M.Map x k M.two)
    (i : N M) (o : M.mem i.v k) :
    (bit (streamReal M x) i).v = M.app x i.v := by
  have e : read M x i.v = M.app x i.v :=
    pick_spec (p:=M.atPair x i.v) (m.2 i.v o).2 (fun _ a => (h.fmap m a).2.symm)
  rw [streamReal,(fnVal M x).bit_tape,val,e]
  rcases h.bool_choice (m.2 i.v o).1 with z|z
  · rw [z,show M.empty = (0 : N M).v from rfl,asN_v,b0]
  · rw [z,show M.one = (1 : N M).v from rfl,asN_v,b1]

theorem bit_graph_read (a : Real M) (i : N M) :
    M.app (graphOf (bit a)) i.v = (bit a i).v := by
  have d := (bitIn a).graph
  apply h.application _ _ _ ((d _).mpr ⟨i,rfl⟩)
  intro z u
  obtain ⟨j,e⟩ := (d _).mp u
  obtain ⟨l,r⟩ := h.ordered_inj e
  obtain rfl := N.ext l
  exact r

theorem bit_graph_real (a : Real M) : real M.toSets (graphOf (bit a)) := by
  have d := (bitIn a).graph
  constructor
  · intro z v
    obtain ⟨i,e⟩ := (d z).mp v
    refine ⟨i.v,i.ok,?_⟩
    rw [bit_graph_read h a i]
    exact e
  · intro x ox
    let i : N M := ⟨x,ox⟩
    rw [show x = i.v from rfl,bit_graph_read h a i]
    refine ⟨?_,(d _).mpr ⟨i,rfl⟩⟩
    change bit a i < S 1
    apply ltS.mpr
    unfold bit
    split
    · exact IU823FO.refl _
    exact zle _

theorem graph_streamReal {x : M.obj} (m : real M.toSets x) :
    graphOf (bit (streamReal M x)) = x := by
  refine h.graph_ext (bit_graph_real h _) m ?_
  intro i oi
  exact (bit_graph_read h _ ⟨i,oi⟩).trans (streamReal_map h m ⟨i,oi⟩ oi)

theorem streamReal_graph (a : Real M) : streamReal M (graphOf (bit a)) = a := by
  apply Real.by_bit
  intro i
  exact N.ext ((streamReal_map h (bit_graph_real h a) i i.ok).trans (bit_graph_read h a i))
end Brief824.Degree
