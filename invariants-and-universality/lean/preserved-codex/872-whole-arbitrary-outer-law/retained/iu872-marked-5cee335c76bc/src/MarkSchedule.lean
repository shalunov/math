import MarkMask
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 4800000
noncomputable section
open ArrayData
variable {D q L b f g W F R P A B C X Y H G J U S T : V}
variable {i j k n m l a x y z t r u v w s p e : V}

variable {K O : V}

/-- Code a parent prefix followed by either zero (no conditioning on
the instruction) or the successor of the instruction number. -/
def MarkQuery (m r i c : V) :=
  ∃ j p, h.Label m r j ∧ M.Enc h.pairTable m j p ∧ M.Enc h.pairTable p i c

theorem mark_query (hm : M.E m M.N) (hr : M.E r h.tape) (hi : M.E i M.N) :
    ∃ c, M.E c M.N ∧ h.MarkQuery m r i c := by
  obtain ⟨j,hj,jr⟩ := h.label_exists hm hr
  obtain ⟨p,hp,mp,_⟩ := h.pair_table_total hm hj
  obtain ⟨c,hc,pc,_⟩ := h.pair_table_total hp hi
  exact ⟨c,hc,j,p,jr,mp,pc⟩

def MarkProbe (T G H K b m r i x : V) := ∃ u v j, MarkAt (M:=M) T G H K x b u v j ∧
  M.Same m r u ∧ (i = M.zero ∨ i = M.succ j)

theorem mark_query_graph (T G H K b : V) :
    ∃ D, ∀ m r i c, M.E r h.tape → h.MarkQuery m r i c → ∀ x, M.E x h.tape →
      (M.App D c x ↔ MarkProbe (M:=M) T G H K b m r i x) := by
  let p := fun c x => ∃ m r i, M.E r h.tape ∧ h.MarkQuery m r i c ∧
    MarkProbe (M:=M) T G H K b m r i x
  obtain ⟨D,_,e⟩ := h.graph M.N h.tape p
    (by unfold p MarkQuery Label DigitsRel Enc MarkProbe MarkAt Same; zf_form)
  refine ⟨D,?_⟩
  intro m r i c hr q x hx
  rw [e]
  constructor
  · rintro ⟨_,_,n,t,l,ht,⟨k,y,z,d,w⟩,u,v,j,atx,same,ok⟩
    obtain ⟨k',y',z',d',w'⟩ := q
    obtain ⟨rfl,rfl⟩ := h.enc_inj w' w
    obtain ⟨rfl,rfl⟩ := h.enc_inj d' d
    exact ⟨u,v,j,atx,same_join (h.label_same hr ht z' z) same,ok⟩
  · intro a
    have hc : M.E c M.N := by
      obtain ⟨_,_,_,_,v⟩ := q
      exact ((h.pairTable_spec _ _ _).mp v).2.2.1
    exact ⟨hc,hx,m,r,i,hr,q,a⟩

def MarkSchedule (T G H K b O L : V) := M.IsFun L M.N M.N ∧
  ∀ m r i c l, M.E r h.tape → h.MarkQuery m r i c → M.App L c l →
    ∀ x y, M.E x h.tape → M.E y h.tape → ¬ M.E x O → ¬ M.E y O → M.Same l x y →
      MarkProbe (M:=M) T G H K b m r i x → MarkProbe (M:=M) T G H K b m r i y

end
end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u
variable {V : Type u} {E : V → V → Prop} (z : ZFAD E)
set_option maxHeartbeats 5000000
noncomputable section
open Ops.Model
variable {D q L b f g W F R P A B C X Y H G J U S T : V}
variable {i j k n m l a x y t r u v w s p e : V}

variable {K O : V}

/-- One exceptional open set and a single internal length graph
simultaneously control all parent cylinders and instruction tests. -/
theorem mark_schedule (T G H K b : V) (hk : E k z.ops.N) :
    ∃ O L, z.model.PrefixCap k z.model.tape O ∧ z.model.MarkSchedule T G H K b O L := by
  let M := z.ops
  let h := z.model
  obtain ⟨D,de⟩ := h.mark_query_graph T G H K b
  let w := fun c O l => ∀ x y, M.E x h.tape → M.E y h.tape → ¬ M.E x O → ¬ M.E y O →
    M.Same l x y → M.App D c x → M.App D c y
  let p := fun c O => ∃ l, M.E l M.N ∧ w c O l
  obtain ⟨O,co,each⟩ := z.prefix_spill hk p (by unfold p w Ops.Same; zf_form) (by
    intro c j hc add
    obtain ⟨m,hm,_,un⟩ := h.add_total hk hc
    obtain rfl := un _ add
    obtain ⟨A,ae⟩ := h.sep h.tape (M.App D c) (by zf_form)
    obtain ⟨P,l,hl,cp,cut⟩ := z.mark_window A (h.ind.2 _ hm)
    exact ⟨P,cp,l,hl,fun x y hx hy xp yp eq dx =>
      ((ae y).mp (cut _ _ hx hy xp yp eq ((ae _).mpr ⟨hx,dx⟩))).2⟩)
  obtain ⟨L,fl,le⟩ := h.least_map M.N (fun c l => w c O l)
    (by unfold w Ops.Same; zf_form) (by
      intro c hc
      obtain ⟨P,po,l,hl,wp⟩ := each c hc
      exact ⟨l,hl,fun x y hx hy xo yo => wp x y hx hy
        (fun a => xo (po _ a)) (fun a => yo (po _ a))⟩)
  refine ⟨O,L,co,fl,?_⟩
  intro m r i c l hr q cl x y hx hy xo yo eq dx
  exact (de _ _ _ _ hr q _ hy).mp
    ((le _ _ cl).1 _ _ hx hy xo yo eq ((de _ _ _ _ hr q _ hx).mpr dx))

end
end IU872.ZF.ZFAD
