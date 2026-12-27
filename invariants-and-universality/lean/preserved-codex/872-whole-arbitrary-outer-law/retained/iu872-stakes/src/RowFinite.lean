import RowJoint

/-! Finiteness is the original injection predicate. The bound on the
row indices is derived by internal induction on the target ordinal. -/
namespace IU872.ZF
universe u
variable {V : Type u}
set_option maxHeartbeats 4000000

namespace Ops.Model
variable {M : Ops V} (h : M.Model)
variable {I D a q L F H C J K G x y i n : V}
local notation "X" => M.El (h.space I D)

include h in
theorem row_bounded (sub : M.Sub I M.N) (fin : M.Finite I) :
    ∃ k, M.E k M.N ∧ M.Sub I k := by
  obtain ⟨n,e,hn,fe,inj⟩ := fin
  let P := fun m => ∃ k, M.E k M.N ∧ ∀ i j, M.App e i j → M.E j m → M.E i k
  have step (m) (_ : M.E m M.N) (old : P m) : P (M.succ m) := by
    obtain ⟨k,hk,hit⟩ := old
    by_cases ex : ∃ i, M.App e i m
    · obtain ⟨i,im⟩ := ex
      have hi := sub i (h.app_mem fe im).1
      obtain ⟨l,hl,kl,il⟩ := h.take_max hk (h.ind.2 _ hi)
      refine ⟨l,hl,?_⟩
      intro j t jt et
      rcases h.succ.mp et with u|rfl
      · exact kl _ (hit j t jt u)
      · exact (inj _ _ _ im jt) ▸ il _ h.ord_next
    · refine ⟨k,hk,fun i j ij a => hit _ _ ij ((h.succ.mp a).resolve_right ?_)⟩
      intro eq
      exact ex ⟨i,eq ▸ ij⟩
  obtain ⟨k,hk,hit⟩ := h.nat_ind P (by unfold P; zf_form)
    ⟨_,h.ind.1,fun _ _ _ e' => (h.empty e').elim⟩ step hn
  refine ⟨k,hk,?_⟩
  intro i hi
  obtain ⟨j,hj,ij,_⟩ := fe.2 _ hi
  exact hit _ _ ij hj

namespace ArrayData
variable {h} (A : h.ArrayData D q I a)
local notation "R" => M.El (h.space I h.tape)

theorem row_infinite (bad : A.NoCollision) : ¬ M.Finite I := by
  intro fin
  obtain ⟨n,hn,bd⟩ := h.row_bounded A.subset fin
  obtain ⟨G,fg,both⟩ := bad
  obtain ⟨u,ou⟩ := h.fiber_point both
  obtain ⟨v,miss⟩ := h.fiber_point ou
  let x := A.draws.eval u
  let y := A.draws.eval v
  have eq : h.hybrid n x y = x := by
    apply Subtype.ext
    symm
    apply h.fun_ext (h.space_iff.mp x.property) (h.space_iff.mp (h.hybrid n x y).property)
    exact fun i hi w iw => (h.hybrid_spec n x y i w).mpr (.inl ⟨bd i hi,iw⟩)
  obtain ⟨t,_,gt,_⟩ := fg.2 _ x.property
  exact miss ⟨n,hn⟩ t gt (show M.App G (h.hybrid n x y).val t by rw [eq]; exact gt)

end ArrayData
end Ops.Model
end IU872.ZF

