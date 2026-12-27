import MarkSchedule
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 4800000
noncomputable section
open ArrayData
variable {D q L b f g W F R P A B C X Y H G J U S T : V}
variable {i j k n m l a x y z t r u v w s p e : V}

variable {K O Z : V}

/-- Uniform over the actual past values and over all sufficiently
long internal input windows. The two digit tests admit a coupling
with error at most the alternative's missing fraction. -/
def MarkComparison (T G H K b O : V) :=
  ∀ m r i n, M.E m M.N → M.E r h.tape → M.E i M.N → M.E n M.N →
    ∃ l, M.E l M.N ∧ ∀ a X Y, h.MarkCells T G H K a b r m n i X Y →
      ∀ t, M.E t M.N → M.Sub l t → ∀ v, ∃ A B D C S E Q,
        h.MarkBank X Y O t n v A B D C ∧ h.MarkCoupling A B D C S E Q ∧
          ((∃ y, M.E y B) → ∀ k, M.DPrice k (h.prod E B) (h.prod A B) ↔ M.DPrice k E A)

theorem mark_comparison (s : h.MarkSchedule T G H K b O L) : h.MarkComparison T G H K b O := by
  intro m r i n hm hr hi hn
  obtain ⟨p,hp,pp⟩ := h.mark_query hm hr h.ind.1
  obtain ⟨q,hq,qq⟩ := h.mark_query hm hr (h.ind.2 _ hi)
  obtain ⟨u,hu,pu,_⟩ := s.1.2 _ hp
  obtain ⟨w,hw,qw,_⟩ := s.1.2 _ hq
  obtain ⟨j,hj,uj,wj⟩ := h.take_max hu hw
  obtain ⟨l,hl,jl,nl⟩ := h.take_max hj (h.ind.2 _ hn)
  refine ⟨l,hl,?_⟩
  intro a X Y e t ht lt v
  have nt := lt _ (nl _ h.ord_next)
  have sub : M.Sub Y X := by
    intro x hx
    obtain ⟨hx,p,u,v,c,d⟩ := (e.refine x).mp hx
    exact (e.parent _).mpr ⟨hx,p,u,v,i,c,d⟩
  have parent : h.MarkWindow X O t := by
    intro x y hx hy xo yo eq xc
    obtain ⟨_,past,d,g,k,z,a'⟩ := (e.parent _).mp xc
    obtain ⟨d',g',k',z',a'',_⟩ := s.2 _ _ _ _ _ hr pp pu _ _ hx hy xo yo
      (same_cut eq (fun _ b => lt _ (jl _ (uj _ b)))) ⟨d,g,k,z,a',.inl rfl⟩
    exact (e.parent _).mpr ⟨hy,same_join past (same_cut eq ((h.nat_props ht).2 _ nt)),
      d',g',k',z',a''⟩
  have refine : h.MarkWindow Y O t := by
    intro x y hx hy xo yo eq xc
    obtain ⟨_,past,d,g,z,a'⟩ := (e.refine _).mp xc
    obtain ⟨d',g',k',z',a'',cond⟩ := s.2 _ _ _ _ _ hr qq qw _ _ hx hy xo yo
      (same_cut eq (fun _ b => lt _ (jl _ (wj _ b)))) ⟨d,g,i,z,a',.inr rfl⟩
    obtain rfl := h.succ_cancel (cond.resolve_left h.succ_ne_zero)
    exact (e.refine _).mpr ⟨hy,same_join past (same_cut eq ((h.nat_props ht).2 _ nt)),
      d',g',z',a''⟩
  obtain ⟨A,B,D,C,bank⟩ := h.mark_bank ht nt sub parent refine v
  obtain ⟨S,E,Q,c⟩ := h.mark_couple bank
  exact ⟨A,B,D,C,S,E,Q,bank,c,fun ne => h.mark_strip_iff bank ne E⟩

/-- A relative dyadic bound on the alternative's missing fraction
also covers the real tapes in the cell with a wrong instruction.
One bit pays for the sampling exception. -/
theorem mark_wrong_cover (bank : h.MarkBank X Y O l n v A B D C)
    (d : M.Diff A B U) (hk : M.E k M.N) (co : h.PrefixCap (M.succ k) h.tape O)
    (price : M.DPrice (M.succ k) U A) :
    ∃ P, h.PrefixCap k h.tape P ∧ ∀ x, M.E x h.tape → M.E x X → ¬ M.E x Y → M.E x P := by
  have sub : M.Sub U (h.space l M.two) := fun _ e => bank.base _ ((d _).mp e).1
  have cap : M.DPrice (M.succ k) U (h.space l M.two) :=
    h.dprice_iff.mpr (h.room_join (h.dprice_iff.mp price) (h.room_sub bank.base))
  obtain ⟨Q,cq,w⟩ := h.coin_prefix_price bank.size sub cap
  obtain ⟨P,cp,op',qp⟩ := h.cap_pair hk co cq
  refine ⟨P,cp,?_⟩
  intro x hx xx ny
  by_cases xo : M.E x O
  · exact op' _ xo
  obtain ⟨p,fp,px⟩ := h.dyadic_restrict (h.nat_props bank.size).1 (h.space_iff.mp hx)
  obtain ⟨a,b,_⟩ := bank.correct _ _ hx xo fp px
  exact qp _ (w x hx p ((d _).mpr ⟨a.mpr xx,fun e => ny (b.mp e)⟩) px)

/-- Every alternative in a fixed output enumeration is avoided by
every input mark, with one internal schedule of prefix lengths. -/
def MarkDisperse (W P : V) := ∀ z, M.E z W → ∀ k, M.E k M.N →
  ∃ L O, M.IsFun L M.N M.N ∧ h.PrefixCap k h.tape O ∧
    ∀ x i j u v p n, M.App P (M.op x i) u → M.App P (M.op z j) v →
      M.Enc h.pairTable i j p → M.App L p n → M.Same n u v → M.E x O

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


theorem mark_disperse (d : z.model.Degrees D q L) (a : z.model.SingleReading D q L b f g W F)
    (p : z.model.Marked W F P) : z.model.MarkDisperse W P := by
  let h := z.model
  let M := z.ops
  intro y hy k hk
  obtain ⟨G,fg,ge⟩ := h.function M.N h.tape (fun j v => M.App P (M.op y j) v) (by zf_form) (by
    intro j hj
    obtain ⟨v,hv,jv,un⟩ := p.ff.2 _ (h.op_mem.mpr ⟨hy,hj⟩)
    exact ⟨_,hv,jv,fun _ _ b => un _ b⟩)
  obtain ⟨l,O,fl,co,w⟩ := z.mark_spill_grid d a fg hk
  refine ⟨l,O,fl,co,?_⟩
  intro x i j u v t n xi yj e ltn same
  obtain ⟨_,hi,hu,r,xr,ru⟩ := (p.exact_row _ _ _).mp xi
  obtain ⟨_,hj,hv,_⟩ := (p.exact_row _ _ _).mp yj
  exact w _ _ _ _ _ _ _ _ hi e ltn ((ge _ _).mpr ⟨hj,hv,yj⟩) xr hu ru same

end
end IU872.ZF.ZFAD
