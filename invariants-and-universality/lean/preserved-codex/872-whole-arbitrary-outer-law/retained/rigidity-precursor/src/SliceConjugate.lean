import SliceEquiv
import IU881Sets
namespace IU872.ZF.To823
open IU823FO IU881
noncomputable section
universe u
variable {M : Model.{u}} {D Q g : M.obj}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000

def relabel (M : Model.{u}) (Q g d : M.obj) :=
  pick M.empty (fun e => ∃ x y : Real M, d = degree x ∧
    read M g (read M Q x.v) = read M Q y.v ∧ e = degree y)

theorem relabel_def (M : Model.{u}) (Q g : M.obj) :
    IU823FO.V (IU823FO.base M) (relabel M Q g) := by
  unfold relabel
  apply IU823FO.V.pick (r:=fun d e => ∃ x y : Real M, d = degree x ∧
    read M g (read M Q x.v) = read M Q y.v ∧ e = degree y)
  · exact .const _
  · sets881

/-- Conjugate an arbitrary internal map through a quotient with the
verified kernel. Only its unique output class is picked. -/
theorem conjugate (m : Maps M (M.power M.omega) D Q)
    (onto : ∀ v, M.mem v D → ∃ r : Real M, read M Q r.v = v)
    (ker : ∀ r s : Real M, read M Q r.v = read M Q s.v ↔ degree r = degree s)
    (u : Maps M D D g) :
    ∃ K, Maps M (degrees M) (degrees M) K ∧
      ∀ x y : Real M, read M K (degree x) = degree y ↔
        read M g (read M Q x.v) = read M Q y.v := by
  have total (x : Real M) : ∃ y : Real M, read M g (read M Q x.v) = read M Q y.v := by
    obtain ⟨y,h⟩ := onto _ (u.2 _ (m.2 _ ((M.power_spec _ _).mpr x.sub)))
    exact ⟨y,h.symm⟩
  have spec (x y : Real M) (e : read M g (read M Q x.v) = read M Q y.v) :
      relabel M Q g (degree x) = degree y := by
    unfold relabel
    refine pick_spec ⟨x,y,rfl,e,rfl⟩ ?_
    rintro _ ⟨x',y',d,h,rfl⟩
    apply (ker _ _).mp
    rw [← h,← e,(ker _ _).mpr d]
  refine ⟨graphOn M (degrees M) (relabel M Q g),maps_graph (relabel_def M Q g) ?_,?_⟩
  · intro d hd
    obtain ⟨x,rfl⟩ := (mem_degrees _).mp hd
    obtain ⟨y,h⟩ := total x
    rw [spec _ _ h]
    exact in_degrees _
  · intro x y
    rw [rd_graph (relabel_def M Q g) (in_degrees _)]
    refine ⟨?_,spec x y⟩
    intro e
    obtain ⟨w,p⟩ := total x
    exact p.trans ((ker w y).mpr ((spec _ _ p).symm.trans e))
end
end IU872.ZF.To823
