import MatchOpen
import MatchBad

/-! An open exceptional set for the section bound. A bad outer assignment
stays bad after refinement. Compactness bounds the size of the witnesses
needed over each fixed bank of cylinders. -/
namespace IU872.ZF.Ops
universe u
variable {V : Type u} (M : Ops V)

def PairBank (Y Z O a C : V) :=
  ∀ b, M.E b C ↔ M.E b Y ∧ ∀ w, M.E w Z → M.Matches a w → M.Matches b w → M.E w O

def BadCylinder (I K X Z O l n U : V) :=
  ∃ A B a Y C, M.Cells I n A ∧ M.Cells K n B ∧ M.IsFun a A M.two ∧
    M.Bits B Y ∧ M.PairBank Y Z O a C ∧ ¬ M.DPrice l C Y ∧
    ∀ x, M.E x U ↔ M.E x X ∧ M.Matches a x

namespace Model
variable {M} (h : M.Model) {I J K n m A B A' B' a a' C C' Z O l k p : V}
set_option maxHeartbeats 3000000

include h in
theorem pair_bank (Y Z O a : V) : ∃ C, M.PairBank Y Z O a C :=
  h.sep Y (fun b => ∀ w, M.E w Z → M.Matches a w → M.Matches b w → M.E w O)
    (by unfold Matches; zf_form)

private theorem larger_cells (ca : M.Cells I n A) (ca' : M.Cells I m A')
    (s : M.Sub n m) : M.Sub A A' := by
  intro t ht
  obtain ⟨i,j,hi,ni,nj,rfl⟩ := (ca _).mp ht
  exact (ca' _).mpr ⟨i,j,hi,s _ ni,s _ nj,rfl⟩

private theorem sub_matches {a b z : V} (s : M.Sub a b) (m : M.Matches b z) :
    M.Matches a z := fun i j v av => m i j v (s _ av)

/-- Refining the outer assignment expands the allowed inner cylinders. -/
private theorem prior_price (hn : M.E n M.N) (hm : M.E m M.N) (nm : M.Sub n m)
    (cb : M.Cells K n B) (cb' : M.Cells K m B') (ext : M.Sub a a')
    (old : M.PairBank (h.space B M.two) Z O a C)
    (new : M.PairBank (h.space B' M.two) Z O a' C')
    (price : M.DPrice l C' (h.space B' M.two)) :
    M.DPrice l C (h.space B M.two) := by
  refine h.dprice_iff.mpr (h.dyadic_pullback (h.df_cells hn cb) (h.df_cells hm cb')
    (larger_cells cb cb' nm) (fun _ e => ((old _).mp e).1) ?_ price)
  intro b c hb fc bc
  exact (new _).mpr ⟨h.space_iff.mpr fc,fun w hw aw cw =>
    ((old _).mp hb).2 w hw (sub_matches ext aw) (sub_matches bc cw)⟩

private theorem same_array {x : V} (ca : M.Cells I n A) (inc : M.Sub A A')
    (fa : M.IsFun a A M.two) (fa' : M.IsFun a' A' M.two)
    (hx : M.E x (h.space I h.tape)) (ax : M.Matches a x) (ax' : M.Matches a' x) :
    M.Sub a a' := by
  intro t ht
  obtain ⟨c,v,hc,_,rfl⟩ := fa.1 _ ht
  obtain ⟨u,_,au,_⟩ := fa'.2 _ (inc _ hc)
  obtain ⟨i,j,_,_,_,rfl⟩ := (ca _).mp hc
  obtain ⟨r,xr,rv⟩ := ax i j v ht
  obtain ⟨s,xs,su⟩ := ax' _ _ _ au
  have fx := h.space_iff.mp hx
  obtain rfl := h.app_unique fx xr xs
  exact (h.app_unique (h.space_iff.mp (h.app_mem fx xr).2) su rv) ▸ au

theorem bad_open (I K Z O l : V) :
    ∃ W P, M.SquareOpen I (h.space I h.tape) P ∧
      (∀ n U, M.E n M.N → M.App W n U → M.SquareOpen I (h.space I h.tape) U) ∧
      (∀ x, M.E x P ↔ ∃ n U, M.E n M.N ∧ M.App W n U ∧ M.E x U) ∧
      ∀ n U, M.E n M.N → (M.App W n U ↔ M.BadCylinder I K (h.space I h.tape) Z O l n U) := by
  let X := h.space I h.tape
  have fo : M.FO (fun t : V × V => M.BadCylinder I K X Z O l t.1 t.2) := by
    unfold BadCylinder Cells PairBank DPrice Bits Cross Injects IsFun Matches
    zf_form
  obtain ⟨W,_,ew⟩ := h.graph M.N (M.pow X) (M.BadCylinder I K X Z O l) fo
  have iffW (n U) (hn : M.E n M.N) :
      M.App W n U ↔ M.BadCylinder I K X Z O l n U := by
    refine (ew n U).trans ⟨fun a => a.2.2,fun b => ⟨hn,h.pow.mpr ?_,b⟩⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,u⟩ := b
    exact fun _ e => ((u _).mp e).1
  have opens (n U) (hn : M.E n M.N) (u : M.App W n U) : M.SquareOpen I X U := by
    obtain ⟨A,_,a,_,_,ca,_,fa,_,_,_,eq⟩ := (iffW _ _ hn).mp u
    exact ⟨fun _ e => ((eq _).mp e).1,fun x e =>
      ⟨n,A,a,hn,ca,fa,((eq _).mp e).2,fun y hy m => (eq _).mpr ⟨hy,m⟩⟩⟩
  obtain ⟨P,opn,un⟩ := h.dyadic_open_union opens
  exact ⟨W,P,opn,opens,un,iffW⟩

/-- Bound the cost of the union of all bad cylinders, including
certificates from nonstandard stages of the internal naturals. -/
theorem cost_bad_open (sj : M.Sub J M.N) (sub : M.Sub I J) (diff : M.Diff J I K)
    (hk : M.E k M.N) (hl : M.E l M.N) (sum : M.AddTrace k l p)
    (co : M.CostCover J (h.space J h.tape) p O) :
    ∃ P, M.CostCover I (h.space I h.tape) k P ∧
      ∀ x, M.E x (h.space I h.tape) → ¬ M.E x P →
        ∀ n A B a C, M.E n M.N → M.Cells I n A → M.Cells K n B →
          M.IsFun a A M.two → M.Matches a x →
          M.PairBank (h.space B M.two) (h.space J h.tape) O a C →
          M.DPrice l C (h.space B M.two) := by
  obtain ⟨W,P,opn,opens,un,ew⟩ := h.bad_open I K (h.space J h.tape) O l
  refine ⟨P,⟨opn,h.cheap_iff.mpr ?_⟩,?_⟩
  · intro n hn A ca B hb
    have si : M.Sub I M.N := fun _ e => sj _ (sub _ e)
    obtain ⟨m,X,F,hm,ax,cx,bank,ext⟩ := h.dyadic_refine si opens un hn ca hb
    refine h.dyadic_pullback (h.df_cells hn ca) (h.df_cells hm cx) ax
      (fun _ e => ((hb _).mp e).1) ext ?_
    obtain ⟨Y,cy⟩ := h.cells_exist K m
    refine h.split_markov sub diff hk hl sum co hm cx cy (fun _ e => ((bank _).mp e).1) ?_
    intro a' C' af row cap
    obtain ⟨ha',i,U,im,_,iu,cyl⟩ := (bank _).mp af
    have hi := (h.nat_props hm).1 _ im
    obtain ⟨D,H,a,Y',C,cd,ch,fa,bits,old,bad,eU⟩ := (ew _ _ hi).mp iu
    have eq : Y' = h.space H M.two := h.ext fun _ => (bits _).trans h.space_iff.symm
    subst Y'
    have fa' := h.space_iff.mp ha'
    obtain ⟨x,hx,ma'⟩ := h.extend_cell hm cx fa'
    have ma := ((eU _).mp (cyl x hx ma')).2
    have le := (h.nat_props hm).2 _ im
    have ss := h.same_array cd (larger_cells cd cx le) fa fa' hx ma ma'
    exact bad (h.prior_price hi hm le ch cy ss old row cap)
  · intro x hx good n A B a C hn ca cb fa ax row
    apply Classical.byContradiction
    intro fail
    obtain ⟨U,eU⟩ := h.sep (h.space I h.tape) (M.Matches a) (by unfold Matches; zf_form)
    exact good ((un _).mpr ⟨n,U,hn,(ew _ _ hn).mpr ⟨A,B,a,_,C,ca,cb,fa,
      fun _ => h.space_iff,row,fail,eU⟩,(eU _).mpr ⟨hx,ax⟩⟩)

end Model
end IU872.ZF.Ops
