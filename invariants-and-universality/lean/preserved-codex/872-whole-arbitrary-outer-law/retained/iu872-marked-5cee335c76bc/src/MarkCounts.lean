import MarkWindow
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 4800000
noncomputable section
open ArrayData
variable {D q L b f g W F R P A B C X Y H G J U S T : V}
variable {i j k n m l a x y z t r u v w s p e : V}

variable {O K Z : V}

def MarkCount (M : Ops V) (A : V) := ∃ n g, M.E n M.N ∧ Lists M g n A

theorem mark_count (a : h.DFin A) : MarkCount M A := by
  refine h.df_ind a (MarkCount M) (by unfold MarkCount Lists Injects IsFun; zf_form)
    ⟨_,M.zero,h.ind.1,⟨⟨fun _ e => (h.empty e).elim,fun _ e => (h.empty e).elim⟩,
      fun _ _ _ e => (h.empty e).elim⟩,fun _ e => (h.empty e).elim⟩ ?_
  rintro U x W ⟨n,g,hn,ng⟩ nx add
  obtain ⟨f,ff⟩ := h.list_add (a:=⟨n,hn⟩) ng nx add
  exact ⟨_,f,h.ind.2 _ hn,ff⟩

theorem mark_common (hx : M.E x h.tape) (hy : M.E y h.tape)
    (fp : M.IsFun p l M.two) (px : M.Sub p x) (py : M.Sub p y) : M.Same l x y := by
  intro i hi v
  obtain ⟨w,_,iw,_⟩ := fp.2 _ hi
  have xw : M.App x i w := px _ iw
  have yw : M.App y i w := py _ iw
  exact ⟨fun e => h.app_unique (h.space_iff.mp hx) xw e ▸ yw,
    fun e => h.app_unique (h.space_iff.mp hy) yw e ▸ xw⟩

/-- In the common prefix sample space, A is the cell and B its
intersection with the specified instruction. D and C also impose the
next digit test. A zero count is retained rather than divided by. -/
structure MarkBank (X Y O l n v A B D C : V) : Prop where
  size : M.E l M.N
  digit : M.E n l
  base : M.Sub A (h.space l M.two)
  refine : M.Sub B A
  oldTest : ∀ p, M.E p D ↔ M.E p A ∧ M.App p n v
  newTest : ∀ p, M.E p C ↔ M.E p B ∧ M.App p n v
  correct : ∀ x p, M.E x h.tape → ¬ M.E x O → M.IsFun p l M.two → M.Sub p x →
    (M.E p A ↔ M.E x X) ∧ (M.E p B ↔ M.E x Y) ∧
    (M.E p D ↔ M.E x X ∧ M.App x n v) ∧ (M.E p C ↔ M.E x Y ∧ M.App x n v)
  counts : MarkCount M A ∧ MarkCount M B ∧ MarkCount M D ∧ MarkCount M C

theorem mark_bank (hl : M.E l M.N) (nl : M.E n l) (yx : M.Sub Y X)
    (cut : h.MarkWindow X O l) (alt : h.MarkWindow Y O l) (v : V) :
    ∃ A B D C, h.MarkBank X Y O l n v A B D C := by
  let R := h.space l M.two
  let p := fun S a => ∃ x, M.E x h.tape ∧ ¬ M.E x O ∧ M.Sub a x ∧ M.E x S
  obtain ⟨A,ae⟩ := h.sep R (p X) (by unfold p Sub; zf_form)
  obtain ⟨B,be⟩ := h.sep R (p Y) (by unfold p Sub; zf_form)
  obtain ⟨D,de⟩ := h.sep A (fun a => M.App a n v) (by zf_form)
  obtain ⟨C,ce⟩ := h.sep B (fun a => M.App a n v) (by zf_form)
  have da := h.df_sub (h.df_space (h.df_nat hl)) (B:=A) (fun _ a => ((ae _).mp a).1)
  have db := h.df_sub (h.df_space (h.df_nat hl)) (B:=B) (fun _ a => ((be _).mp a).1)
  refine ⟨A,B,D,C,hl,nl,fun _ a => ((ae _).mp a).1,?_,de,ce,?_,
    h.mark_count da,h.mark_count db,h.mark_count (h.df_sub da (fun _ a => ((de _).mp a).1)),
    h.mark_count (h.df_sub db (fun _ a => ((ce _).mp a).1))⟩
  · intro a ha
    obtain ⟨u,x,hx,xo,ax,xy⟩ := (be _).mp ha
    exact (ae _).mpr ⟨u,x,hx,xo,ax,yx _ xy⟩
  · intro x a hx xo fa ax
    have corr (S) (w : h.MarkWindow S O l) : M.E a R ∧ p S a ↔ M.E x S := by
      constructor
      · rintro ⟨_,y,hy,yo,ay,ys⟩
        exact w _ _ hy hx yo xo (h.mark_common hy hx fa ay ax) ys
      exact fun xs => ⟨h.space_iff.mpr fa,x,hx,xo,ax,xs⟩
    have digit : M.App a n v ↔ M.App x n v := by
      refine ⟨fun e => ax _ e,?_⟩
      intro e
      obtain ⟨b,_,ab,_⟩ := fa.2 n nl
      have xb : M.App x n b := ax _ ab
      exact h.app_unique (h.space_iff.mp hx) xb e ▸ ab
    rw [de,ce,ae,be,corr X cut,corr Y alt,digit]
    exact ⟨Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩

/-- The observed event and its refinement on the original input tapes.
a supplies the past digits, b the preliminary block, r the observed parent
prefix and i the proposed instruction. -/
structure MarkCells (T G H K a b r m n i X Y : V) : Prop where
  parent : ∀ x, M.E x X ↔ M.E x h.tape ∧ M.Same n a x ∧
    ∃ u v j, MarkAt (M:=M) T G H K x b u v j ∧ M.Same m r u
  refine : ∀ x, M.E x Y ↔ M.E x h.tape ∧ M.Same n a x ∧
    ∃ u v, MarkAt (M:=M) T G H K x b u v i ∧ M.Same m r u

theorem mark_cells (T G H K a b r m n i : V) :
    ∃ X Y, h.MarkCells T G H K a b r m n i X Y := by
  obtain ⟨X,c⟩ := h.sep h.tape (fun x => M.Same n a x ∧
    ∃ u v j, MarkAt (M:=M) T G H K x b u v j ∧ M.Same m r u)
    (by unfold MarkAt Same; zf_form)
  obtain ⟨Y,d⟩ := h.sep h.tape (fun x => M.Same n a x ∧
    ∃ u v, MarkAt (M:=M) T G H K x b u v i ∧ M.Same m r u)
    (by unfold MarkAt Same; zf_form)
  exact ⟨X,Y,c,d⟩

theorem mark_child_control (index : h.MarkIndex U J) (pairs : h.MarkPairs W f H J Z K)
    (ji : M.App J (M.op r s) i) (hl : M.E l M.N) :
    ∃ w, M.E w M.N ∧ ∀ m, M.Sub w m → ∀ T G a b n X Y,
    h.MarkCells T G H K a b r m n i X Y → ∀ x, M.E x Y →
      ∃ u v, MarkAt (M:=M) T G H K x b u v i ∧ M.Same l s v := by
  obtain ⟨w,hw,c⟩ := h.mark_index_prefix index ji hl
  refine ⟨w,hw,?_⟩
  intro m wm T G a b n X Y e x xy
  obtain ⟨_,_,u,v,atx,same⟩ := (e.refine _).mp xy
  exact ⟨u,v,atx,c _ _ (h.mark_at_index pairs atx) (same_cut same wm)⟩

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

/-- One sample for the two conditioning events and the two digit
numerators, at arbitrary internal precision. Any larger sample length
can be used with the same exceptional open set. -/
theorem mark_sample (event : z.model.MarkCells T G H K a b r m n i X Y)
    (hn : E n z.ops.N) (hk : E k z.ops.N) :
    ∃ O l, E l z.ops.N ∧ z.model.PrefixCap k z.model.tape O ∧
      ∀ t, E t z.ops.N → z.ops.Sub l t → ∀ v, ∃ A B D C,
        z.model.MarkBank X Y O t n v A B D C := by
  let h := z.model
  obtain ⟨P,l,hl,cp,c⟩ := z.mark_window X (h.ind.2 _ hk)
  obtain ⟨Q,j,hj,cq,d⟩ := z.mark_window Y (h.ind.2 _ hk)
  obtain ⟨O,co,po,qo⟩ := h.cap_pair hk cp cq
  obtain ⟨w,hw,lw,jw⟩ := h.take_max hl hj
  obtain ⟨u,hu,wu,nu⟩ := h.take_max hw (h.ind.2 _ hn)
  have sub : z.ops.Sub Y X := by
    intro x hx
    obtain ⟨a,b,u,v,y,r⟩ := (event.refine _).mp hx
    exact (event.parent _).mpr ⟨a,b,u,v,i,y,r⟩
  refine ⟨O,u,hu,co,?_⟩
  intro t ht ut v
  apply h.mark_bank ht (ut _ (nu _ h.ord_next)) sub _ _ v
  · intro x y hx hy xo yo eq
    exact c _ _ hx hy (fun a => xo (po _ a)) (fun a => yo (po _ a))
      (same_cut eq (fun _ e => ut _ (wu _ (lw _ e))))
  · intro x y hx hy xo yo eq
    exact d _ _ hx hy (fun a => xo (qo _ a)) (fun a => yo (qo _ a))
      (same_cut eq (fun _ e => ut _ (wu _ (jw _ e))))

end
end IU872.ZF.ZFAD
