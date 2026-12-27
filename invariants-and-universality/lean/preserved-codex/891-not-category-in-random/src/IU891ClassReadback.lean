import IU891ComputesToTLe
import IU891Gates

/-! Membership and parity on the original carrier. -/
open IU823FO Classical InvariantsUniversality
open InvariantsUniversality.Internal884 (edge op_spec CodeAt MapOn Change)
open IU891.Cover
noncomputable section
open IU881
namespace IU891.CategoryBridge
universe u
attribute [local instance] IU891.ReverseZF.structureOf IU891.ReverseZF.zf
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 5500
variable {M : Model.{u}}

variable {I X Y f x y q : M.obj}

theorem bit_iff (u v : Real M) (i j : N M) :
    bit u i = bit v j ↔ (M.mem i.v u.v ↔ M.mem j.v v.v) := by
  unfold bit
  by_cases a : M.mem i.v u.v <;> by_cases b : M.mem j.v v.v <;>
    simp [a,b,nz,Ne.symm nz]

theorem tail_iff (u v : Real M) :
    Internal884.EZero u.v v.v ↔ IU882.E0 u v := by
  constructor
  · rintro ⟨n,hn,h⟩
    exact ⟨⟨n,hn⟩,fun j hj => (bit_iff _ _ _ _).mpr (h j.v j.ok (nlt hj))⟩
  · rintro ⟨n,h⟩
    refine ⟨n.v,n.ok,fun m hm e => ?_⟩
    let j : N M := ⟨m,hm⟩
    exact (bit_iff _ _ _ _).mp (h j ((total n j).resolve_right e))

theorem class_iff (u : Real M) :
    Internal884.EClass u.v q ↔ q = IU882.cls u := by
  have spec : Internal884.EClass u.v (IU882.cls u) := by
    intro y
    change M.mem y (IU882.cls u) ↔ _
    rw [IU882.cls_spec]
    constructor
    · rintro ⟨v,rfl,h⟩
      exact ⟨v.sub,(tail_iff u v).mpr h⟩
    · rintro ⟨hy,h⟩
      exact ⟨⟨y,hy⟩,rfl,(tail_iff u ⟨y,hy⟩).mp h⟩
  exact ⟨fun h => M.ext _ _ fun y => (h y).trans (spec y).symm,fun h => h.symm ▸ spec⟩

theorem target_iff : Internal884.Target q ↔ M.mem q (IU882.Q M) := by
  rw [IU882.q_spec]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨⟨x,hx⟩,(class_iff ⟨x,hx⟩).mp h⟩
  · rintro ⟨x,e⟩
    exact ⟨x.v,x.sub,(class_iff x).mpr e⟩

theorem double_eq (i : N M) (h : Internal884.Double i.v y) :
    y = (plus i i).v := by
  obtain ⟨d,g,z,t,s⟩ := h
  have all (j : N M) : M.mem (M.ordered j.v (ev j).v) d := by
    apply D.ind (r:=fun k => M.mem (M.ordered k.v (ev k).v) d) _ _ _ j
    · unfold ev; fd
    · rw [ev0]; exact edge_mem.mp z
    · intro k ih
      obtain ⟨u,v,hu,hv,e⟩ := s _ _ _ k.ok (ReverseZF.succ_spec M k.v) (edge_mem.mpr ih)
      rw [(ReverseZF.succ_iff M _ _).mp hv,(ReverseZF.succ_iff M _ _).mp hu] at e
      rw [evS]
      exact edge_mem.mp e
  exact g.2.2 _ _ _ t (edge_mem.mpr (all i))

theorem interleave_eq (a z : Real M) (h : Internal884.Interleave a.v z.v x) :
    x = (join a z).v := by
  let u : Real M := ⟨x,h.1⟩
  have jn : Join a z u := by
    intro i
    obtain ⟨j,k,d,e,h₁,h₂⟩ := h.2 i.v i.ok
    rw [(ReverseZF.succ_iff M _ _).mp e] at h₂
    rw [double_eq i d] at h₁ h₂
    exact ⟨(bit_iff _ _ _ _).mpr h₁,(bit_iff _ _ _ _).mpr h₂⟩
  refine congrArg Real.v (show u = join a z from ?_)
  apply Real.by_bit
  intro i
  rcases parity i with ⟨k,rfl|rfl⟩
  · exact (jn k).1.trans (join_spec a z k).1.symm
  · exact (jn k).2.trans (join_spec a z k).2.symm

theorem maps_edge (g : Maps M X Y f) :
    edge f x y ↔ M.mem x X ∧ y = read M f x := by
  rw [edge_mem,g.1]
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨rfl,k⟩ := op_inj (M:=M) e
    exact ⟨ha,k⟩
  · rintro ⟨h,rfl⟩
    exact ⟨x,h,rfl⟩

theorem physical_list (a : M.obj) (h : lists M I a) : Internal884.TapeList I a := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := (h.2.1 t).mp ht
    exact ⟨i,_,hi,(M.power_spec _ _).mp (h.2.2 i hi),op_spec.mpr rfl⟩
  · intro i hi
    exact ⟨_,(maps_edge h.2).mpr ⟨hi,rfl⟩⟩
  · exact fun _ _ _ u v => ((maps_edge h.2).mp u).2.trans ((maps_edge h.2).mp v).2.symm

end IU891.CategoryBridge
