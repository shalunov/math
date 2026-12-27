import ReadPersist

namespace IU872.ZF
universe u
variable {V : Type u}
set_option maxHeartbeats 6000000
noncomputable section
namespace Ops.Model.ArrayData
variable {M : Ops V} {h : M.Model} {D q I a L G K F r x v t u w n m i j c k l b W Y Z B P H U C : V}
variable (A : h.ArrayData D q I a)
local notation "X" => M.El (h.space I D)

def Rejects (h : M.Model) (F u i r : V) := ∃ v, M.App F r v ∧ ¬ RowBits h v i u

def Safe (h : M.Model) (I K F u n m r : V) := ∀ t, M.E t K → Band h I n m r t →
  ∀ i, M.E i n → Rejects h F u i t

theorem reject_window (rd : A.Readback G K F) (rk : M.E r K) (rx : A.CoinDraw r x)
    (xv : M.App G x v) (miss : ¬ M.E u v) (hu : M.E u h.tape) (hi : M.E i M.N) :
    ∃ m, M.E m M.N ∧ ∀ t, M.E t K → M.Same m r t → Rejects h F u i t := by
  obtain ⟨w,_,rw,_⟩ := rd.ff.2 _ rk
  obtain ⟨y,fy,read,all⟩ := rd.lists r w x v rw rx xv
  obtain ⟨a,ha,ia,_⟩ := fy.2 _ hi
  have ex : ∃ j b, M.E j M.N ∧ M.App u j b ∧ ¬ M.App a j b := by
    apply Classical.byContradiction
    intro no
    have eq := h.fun_ext (h.space_iff.mp hu) (h.space_iff.mp ha)
      (fun j hj b jb => Classical.byContradiction fun f => no ⟨j,b,hj,jb,f⟩)
    exact miss ((all _).mpr ⟨i,eq.symm ▸ ia⟩)
  obtain ⟨j,b,hj,jb,ab⟩ := ex
  obtain ⟨k,hk,e,_⟩ := h.pair_table_total hi hj
  obtain ⟨m,hm,each⟩ := rd.continuous _ _ _ rw (h.ind.2 _ hk)
  refine ⟨m,hm,?_⟩
  intro t tk s
  obtain ⟨w',_,tw,_⟩ := rd.ff.2 _ tk
  exact ⟨_,tw,fun row => ab ((read i hi a ia j k e b).mpr
    ((each _ _ tw s k h.ord_next b).mpr ((row j k e b).mp jb)))⟩

def Refines (h : M.Model) (I n m r l t : V) := M.Sub m l ∧ Band h I n m r t

theorem band_back (ref : Refines h I n m r l t) {z : V}
    (e : Band h I (M.succ n) l t z) : Band h I n m r z :=
  band_trans ref.2 ⟨same_cut e.1 ref.1,fun i hi => e.2 i (h.succ.mpr (.inl hi))⟩

theorem safe_transfer (e : Safe h I K F u n m r) (b : Band h I n m r t) :
    Safe h I K F u n m t := fun _ a d => e _ a (band_trans b d)

theorem safe_step (rd : A.Readback G K F) (rk : M.E r K) (rx : A.CoinDraw r x)
    (xv : M.App G x v) (miss : ¬ M.E u v) (hu : M.E u h.tape)
    (hn : M.E n M.N) (hm : M.E m M.N) (safe : Safe h I K F u n m t)
    (b : Band h I n m t r) :
    ∃ l, M.E l M.N ∧ Refines h I n m t l r ∧ Safe h I K F u (M.succ n) l r := by
  obtain ⟨j,hj,all⟩ := A.reject_window rd rk rx xv miss hu hn
  obtain ⟨l,hl,ml,jl⟩ := h.take_max hm hj
  refine ⟨l,hl,⟨ml,b⟩,?_⟩
  intro w wk d i hi
  rcases h.succ.mp hi with e|rfl
  · exact safe w wk (band_back ⟨ml,b⟩ d) i e
  exact all w wk (same_cut d.1 jl)

end Ops.Model.ArrayData
namespace ZFAD
variable {E : V → V → Prop} (z : ZFAD E)
variable {D q I a L G K F J b i x v t n m r l c B H W Y Z : V}
local notation "X" => z.ops.El (z.model.space I D)

end ZFAD
end
end IU872.ZF

