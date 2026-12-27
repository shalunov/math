import MatchReadback

/-! Countability of a union of tape fibers, with internal choices of
taped enumerations. Unused addresses take the zero tape. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
open ArrayData
set_option maxHeartbeats 5000000

theorem mark_countable_tape {S : V} (s : M.Sub S h.tape) (c : M.Countable S) :
    ∃ t, M.E t h.tape ∧ ∀ x, M.E x S → ∃ i, M.E i M.N ∧ RowBits h t i x := by
  obtain ⟨e,fe,inj⟩ := c
  obtain ⟨z,fz,_⟩ := h.function M.N M.two (fun _ v => v = M.zero) (by zf_form)
    (fun _ _ => ⟨_,h.zero_bit,rfl,fun _ _ r => r⟩)
  have hz : M.E z h.tape := h.space_iff.mpr fz
  let p := fun i x => M.App e x i ∨ (¬ ∃ u, M.App e u i) ∧ x = z
  have total (i) (_ : M.E i M.N) :
      ∃ x, M.E x h.tape ∧ p i x ∧ ∀ u, M.E u h.tape → p i u → u = x := by
    by_cases a : ∃ x, M.App e x i
    · obtain ⟨x,xi⟩ := a
      exact ⟨x,s x (h.app_mem fe xi).1,.inl xi,fun u _ v =>
        inj _ _ _ (v.resolve_right fun w => w.1 ⟨x,xi⟩) xi⟩
    · exact ⟨z,hz,.inr ⟨a,rfl⟩,fun u _ v => (v.resolve_left fun b => a ⟨u,b⟩).2⟩
  obtain ⟨w,fw,d⟩ := h.function M.N h.tape p (by unfold p; zf_form) total
  obtain ⟨t,ht,r⟩ := h.lists_tape fw
  refine ⟨t,ht,fun x hx => ?_⟩
  obtain ⟨i,hi,xi,_⟩ := fe.2 _ hx
  exact ⟨i,hi,r _ hi _ ((d _ _).mpr ⟨hi,s _ hx,.inl xi⟩)⟩

end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u
variable {V : Type u} {E : V → V → Prop} (z : ZFAD E)
open Ops.Model.ArrayData
set_option maxHeartbeats 5000000

/-- A single internal injection of the original input set. Its value
encodes a base index and an address in the selected fiber enumeration. -/
theorem mark_fiber_union {A B f : V} (a : z.ops.Sub A z.model.tape)
    (b : z.ops.Countable B) (m : z.ops.IsFun f A B)
    (localC : ∀ y, E y B → ∃ S, z.ops.Countable S ∧
      ∀ x, E x S ↔ E x A ∧ z.ops.App f x y) : z.ops.Countable A := by
  let M := z.ops
  let h := z.model
  let p := fun y t => ∀ x, M.App f x y → ∃ i, M.E i M.N ∧ RowBits h t i x
  obtain ⟨G,_,g⟩ := h.graph B h.tape p (by unfold p RowBits Ops.Enc; zf_form)
  have total (y) (hy : E y B) : ∃ t, E t h.tape ∧ M.App G y t := by
    obtain ⟨S,c,s⟩ := localC _ hy
    obtain ⟨t,ht,r⟩ := h.mark_countable_tape (fun x hx => a _ ((s _).mp hx).1) c
    exact ⟨t,ht,(g _ _).mpr ⟨hy,ht,fun x xy => r _ ((s _).mpr ⟨(h.app_mem m xy).1,xy⟩)⟩⟩
  obtain ⟨T,ft,ok⟩ := z.choice b G total
  obtain ⟨e,fe,inj⟩ := b
  let q := fun x n => ∃ y t j i, M.App f x y ∧ M.App T y t ∧ M.App e y j ∧
    M.Enc h.pairTable j i n ∧ RowBits h t i x
  have codes (x) (hx : E x A) : ∃ n, E n M.N ∧ q x n := by
    obtain ⟨y,hy,xy,_⟩ := m.2 _ hx
    obtain ⟨t,_,yt,_⟩ := ft.2 _ hy
    obtain ⟨j,hj,yj,_⟩ := fe.2 _ hy
    obtain ⟨i,hi,r⟩ := ((g _ _).mp (ok _ _ yt)).2.2 x xy
    obtain ⟨n,hn,c,_⟩ := h.pair_table_total hj hi
    exact ⟨n,hn,y,t,j,i,xy,yt,yj,c,r⟩
  obtain ⟨F,ff,d⟩ := h.least_map A q (by unfold q RowBits Ops.Enc; zf_form) codes
  refine ⟨F,ff,?_⟩
  intro x u n xn un
  obtain ⟨y,t,j,i,_,yt,yj,c,r⟩ := (d _ _ xn).1
  obtain ⟨v,w,k,l,_,vw,vk,e',s⟩ := (d _ _ un).1
  obtain ⟨_,_,_,unique⟩ := h.unpair_total (h.app_mem ff xn).2
  obtain ⟨rfl,rfl⟩ := unique _ _ c
  obtain ⟨rfl,rfl⟩ := unique _ _ e'
  obtain rfl := inj _ _ _ yj vk
  obtain rfl := h.app_unique ft yt vw
  exact h.row_bits_eq (a _ (h.app_mem ff xn).1) (a _ (h.app_mem ff un).1) r s
    ((h.pairTable_spec _ _ _).mp c).2.1

end IU872.ZF.ZFAD
