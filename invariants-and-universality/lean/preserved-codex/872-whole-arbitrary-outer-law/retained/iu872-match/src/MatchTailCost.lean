import MatchTail
import MatchHalf
import MatchBits

/-! A tail event that can be approximated by a window test at arbitrary
dyadic precision has a decision in the original fair law. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model) {I K L T H g O P k n m : V}
set_option maxHeartbeats 3000000

private theorem patch_bits {b w : V} (fb : M.IsFun b L M.two)
    (hw : M.E w (h.space I h.tape)) (sub : M.Sub L (h.prod I M.N)) :
    ∃ x, M.E x (h.space I h.tape) ∧ M.Matches b x ∧ M.Off I L x w := by
  let p := fun i t => ∀ j, M.E j M.N → ∀ v, M.App t j v ↔
    M.App b (M.op i j) v ∨ ¬ M.E (M.op i j) L ∧ ∃ u, M.App w i u ∧ M.App u j v
  have fw := h.space_iff.mp hw
  have tot (i) (hi : M.E i I) : ∃ t, M.E t h.tape ∧ p i t ∧
      ∀ s, M.E s h.tape → p i s → s = t := by
    obtain ⟨u,hu,wu,uniq⟩ := fw.2 _ hi
    let d := fun j v => M.App b (M.op i j) v ∨ ¬ M.E (M.op i j) L ∧ M.App u j v
    have bit (j) (hj : M.E j M.N) : ∃ v, M.E v M.two ∧ d j v ∧
        ∀ r, M.E r M.two → d j r → r = v := by
      by_cases e : M.E (M.op i j) L
      · obtain ⟨v,hv,bv,uv⟩ := fb.2 _ e
        exact ⟨v,hv,.inl bv,fun _ _ a => uv _ (a.resolve_right (fun r => r.1 e))⟩
      · obtain ⟨v,hv,av,uv⟩ := (h.space_iff.mp hu).2 _ hj
        exact ⟨v,hv,.inr ⟨e,av⟩,fun _ _ a =>
          uv _ (a.resolve_left (fun r => e (h.app_mem fb r).1)).2⟩
    obtain ⟨t,ft,et⟩ := h.function M.N M.two d (by unfold d; zf_form) bit
    have pt : p i t := by
      intro j hj v
      rw [et]
      constructor
      · rintro ⟨_,_,a|⟨e,uv⟩⟩
        · exact .inl a
        · exact .inr ⟨e,u,wu,uv⟩
      · rintro (a|⟨e,s,ws,sv⟩)
        · exact ⟨hj,(h.app_mem fb a).2,.inl a⟩
        · obtain rfl := uniq _ ws
          exact ⟨hj,(h.app_mem (h.space_iff.mp hu) sv).2,.inr ⟨e,sv⟩⟩
    exact ⟨t,h.space_iff.mpr ft,pt,fun s hs ps =>
      h.fun_ext (h.space_iff.mp hs) ft fun j hj v sv => (pt j hj v).mpr ((ps j hj v).mp sv)⟩
  obtain ⟨x,fx,ex⟩ := h.function I h.tape p (by unfold p; zf_form) tot
  refine ⟨x,h.space_iff.mpr fx,?_,?_⟩
  · intro i j v a
    obtain ⟨hi,hj⟩ := h.op_mem.mp (sub _ (h.app_mem fb a).1)
    obtain ⟨t,_,xt,_⟩ := fx.2 _ hi
    exact ⟨t,xt,(((ex _ _).mp xt).2.2 j hj v).mpr (.inl a)⟩
  · intro i j _ hj e t u xt wu v
    rw [((ex _ _).mp xt).2.2 j hj v]
    constructor
    · rintro (a|⟨_,s,ws,sv⟩)
      · exact (e (h.app_mem fb a).1).elim
      · exact h.app_unique fw ws wu ▸ sv
    · exact fun uv => .inr ⟨e,u,wu,uv⟩

private theorem tail_transfer {b c u t w : V} (hm : M.E m M.N) (cl : M.Cells I m L)
    (diff : M.Diff L K T) (fb : M.IsFun b L M.two)
    (ft : M.IsFun t T M.two) (tb : M.Sub t b) (tu : M.Sub t u) (cu : M.Sub c u)
    (hw : M.E w (h.space I h.tape)) (uw : M.Matches u w) :
    M.Matches c w ∧ ∃ x, M.E x (h.space I h.tape) ∧ M.Matches b x ∧ M.Off I K x w := by
  have sub : M.Sub L (h.prod I M.N) := by
    intro d hd
    obtain ⟨i,j,hi,_,mj,rfl⟩ := (cl _).mp hd
    exact h.op_mem.mpr ⟨hi,(h.nat_props hm).1 _ mj⟩
  obtain ⟨x,hx,bx,off⟩ := h.patch_bits fb hw sub
  refine ⟨fun _ _ _ a => uw _ _ _ (cu _ a),x,hx,bx,?_⟩
  intro i j hi hj nk r s xr ws v
  by_cases e : M.E (M.op i j) L
  · obtain ⟨a,_,ta,_⟩ := ft.2 _ ((diff _).mpr ⟨e,nk⟩)
    obtain ⟨r',xr',ra⟩ := bx i j a (tb _ ta)
    obtain ⟨s',ws',sa⟩ := uw i j a (tu _ ta)
    have fx := h.space_iff.mp hx
    have fw := h.space_iff.mp hw
    obtain rfl := h.app_unique fx xr xr'
    obtain rfl := h.app_unique fw ws ws'
    exact ⟨fun rv => h.app_unique (h.space_iff.mp (h.app_mem fx xr).2) ra rv ▸ sa,
      fun sv => h.app_unique (h.space_iff.mp (h.app_mem fw ws).2) sa sv ▸ ra⟩
  · exact off _ _ hi hj e r s xr ws v

/-- Test half the prefixes together at the cost of one price bit. -/
theorem cost_open_tail (si : M.Sub I M.N) (hn : M.E n M.N) (ck : M.Cells I n K)
    (sh : M.Sub H (h.space K M.two))
    (ig : M.Injects g (h.space K M.two) (h.prod M.two H))
    (co : M.CostCover I (h.space I h.tape) (M.succ k) O) :
    ∃ P, M.CostCover I (h.space I h.tape) k P ∧
      ∀ x, M.E x P ↔ M.E x (h.space I h.tape) ∧
        ∀ w, M.E w (h.space I h.tape) → M.Off I K x w →
          (∃ c, M.E c H ∧ M.Matches c w) → M.E w O := by
  obtain ⟨P,opn,ep⟩ := h.open_tail si hn ck sh co.1
  refine ⟨P,⟨opn,h.cheap_iff.mpr ?_⟩,ep⟩
  intro d hd D cd A ca
  obtain ⟨m,hm,nm,dm⟩ := h.take_max hn hd
  obtain ⟨L,cl⟩ := h.cells_exist I m
  have kl : M.Sub K L := by
    intro q hq
    obtain ⟨i,j,hi,ni,nj,rfl⟩ := (ck _).mp hq
    exact (cl _).mpr ⟨i,j,hi,nm _ ni,nm _ nj,rfl⟩
  have dl : M.Sub D L := by
    intro q hq
    obtain ⟨i,j,hi,di,dj,rfl⟩ := (cd _).mp hq
    exact (cl _).mpr ⟨i,j,hi,dm _ di,dm _ dj,rfl⟩
  obtain ⟨T,diff⟩ := h.sep L (fun x => ¬ M.E x K) (by zf_form)
  obtain ⟨B,cb⟩ := h.inside_exists (h.space L M.two) (h.space I h.tape) P
  obtain ⟨F,cf⟩ := h.inside_exists (h.space L M.two) (h.space I h.tape) O
  have cap := h.dprice_iff.mpr (h.cheap_iff.mp co.2 _ hm _ cl _ cf)
  refine h.dyadic_pullback (h.df_cells hd cd) (h.df_cells hm cl) dl
    (fun _ e => ((ca _).mp e).1) ?_ (h.half_price kl diff ig sh
      (fun _ e => ((cb _).mp e).1) ?_ cap)
  · intro a b aa fb ab
    exact (cb _).mpr ⟨h.space_iff.mpr fb,fun w hw bw =>
      ((ca _).mp aa).2 w hw (fun _ _ _ av => bw _ _ _ (ab _ av))⟩
  · intro b c u t bb ch fu ft tb tu cu
    refine (cf _).mpr ⟨h.space_iff.mpr fu,?_⟩
    intro w hw uw
    obtain ⟨fb,inside⟩ := (cb _).mp bb
    obtain ⟨cw,x,hx,bx,off⟩ := h.tail_transfer hm cl diff (h.space_iff.mp fb) ft tb tu cu hw uw
    exact ((ep _).mp (inside x hx bx)).2 _ hw off ⟨c,ch,cw⟩

end IU872.ZF.Ops.Model
