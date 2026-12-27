import SliceJoin
import IU881Statement
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {k l n B : V}
set_option maxHeartbeats 5000000
set_option maxRecDepth 4500
include h

theorem slice_split_words (hk : M.E k M.N) (hl : M.E l M.N) (sm : M.AddTrace k l n) :
    Room M (h.space n M.two) (h.prod (h.space k M.two) (h.space l M.two)) := by
  let P := fun l => ∀ p, M.AddTrace k l p → ∀ A B C, M.Bits l A → M.Bits p B →
    M.Cross (h.space k M.two) A C → Room M B C
  have fo : M.FO P := by
    unfold P AddTrace Room Bits Cross Injects IsFun
    zf_form
  have make (l) (v : ∀ p, M.AddTrace k l p →
      Room M (h.space p M.two) (h.prod (h.space k M.two) (h.space l M.two))) : P l := by
    intro p t A B C a b c
    have ca : A = h.space l M.two := h.ext fun _ => (a _).trans h.space_iff.symm
    have cb : B = h.space p M.two := h.ext fun _ => (b _).trans h.space_iff.symm
    have cc : C = h.prod (h.space k M.two) A := h.ext fun _ => (c _).trans h.prod_iff.symm
    rw [cc,cb,ca]
    exact v _ t
  have start : P M.zero := by
    apply make
    intro p t
    obtain rfl := h.add_eq hk h.ind.1 t (h.add_peano hk).1
    obtain ⟨y,e⟩ := h.st_inhabited M.zero
    exact h.room_rel (fun x u => u = M.op x y) (by zf_form)
      (fun _ hx => ⟨_,h.op_mem.mpr ⟨hx,e⟩,rfl,fun _ _ g => g⟩)
      (fun _ _ _ _ _ f g => (h.op_inj.mp (f.symm.trans g)).1)
  have step (i) (hi : M.E i M.N) (ih : P i) : P (M.succ i) := by
    apply make
    intro p t
    obtain ⟨q,_,eq,_⟩ := h.add_total hk hi
    obtain rfl := h.add_eq hk (h.ind.2 _ hi) t ((h.add_peano hk).2 _ _ hi eq)
    have v := ih q eq _ _ _ (fun _ => h.space_iff) (fun _ => h.space_iff) (fun _ => h.prod_iff)
    exact h.room_join (h.st_word_tag _).2 (h.room_join (h.room_tag v)
      (h.room_join h.st_tag_shift (h.room_prod (h.room_id _) (h.st_word_tag i).1)))
  exact h.nat_ind P fo start step hl _ sm _ _ _ (fun _ => h.space_iff)
    (fun _ => h.space_iff) (fun _ => h.prod_iff)

theorem slice_price (hk : M.E k M.N) (hl : M.E l M.N) (sm : M.AddTrace k l n)
    (d : M.DPrice k B (h.space n M.two)) : Room M B (h.space l M.two) := by
  have e := h.room_join (h.ballot_flip B (h.space k M.two)) (h.room_join (h.dprice_iff.mp d)
    (h.room_join (h.slice_split_words hk hl sm) (h.ballot_flip _ _)))
  obtain ⟨_,t⟩ := e
  exact h.dyadic_cancel (h.df_space (h.df_nat hl)) (h.df_space (h.df_nat hk))
    (h.st_inhabited _) t
end IU872.ZF.Ops.Model

namespace IU872.ZF.To823
open IU823FO
noncomputable section
universe u
variable {X : Type u} {E : X → X → Prop} (z : ZFAD E)
set_option maxHeartbeats 1800000

theorem read_app {t i v A B : X} (f : z.ops.IsFun t A B) (a : z.ops.App t i v) :
    read (face z) t i = v :=
  pick_spec (p:=(face z).atPair t i) a (fun _ y => z.model.app_unique f y a)

theorem val_app {t A : X} (f : z.ops.IsFun t A z.ops.N)
    (i v : N (face z)) (a : z.ops.App t i.v v.v) : val (face z) t i = v := by
  unfold IU823FO.val
  rw [read_app z f a,asN_v]

theorem plus_trace (k m : N (face z)) :
    z.ops.AddTrace k.v m.v (plus k m).v := by
  obtain ⟨s,hs,ht,_⟩ := z.model.add_total k.ok m.ok
  have e : (plus k m).v = s := by
    obtain ⟨t,ft,x,v,step⟩ := ht
    have tr : Trace k (fun _ i => S i) m t := by
      refine ⟨val_app z ft 0 k x,?_⟩
      intro i hi
      obtain ⟨j,hj,ij,_⟩ := ft.2 i.v (z.model.succ.mpr (.inl hi))
      let r : N (face z) := ⟨j,hj⟩
      rw [val_app z ft i r ij]
      exact val_app z ft (S i) (S r) (step _ hi _ ij)
    have last := val_app z ft m ⟨s,hs⟩ v
    exact congrArg N.v (tr.unique.trans last)
  rw [e]
  exact ht
end
end IU872.ZF.To823
