import DyadicAE
import Statement872

/-! Concatenating two internal binary words by induction on the length
of the second word. All intermediate functions are internal graphs. -/

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {k l p g : V}

set_option maxHeartbeats 2000000

private theorem words_empty (k : V) :
    ∃ g, M.Injects g (h.prod (h.space k M.two) (h.space M.zero M.two)) (h.space k M.two) := by
  let X := h.prod (h.space k M.two) (h.space M.zero M.two)
  let r := fun i a => ∃ b, i = M.op a b
  have tot (i) (hi : M.E i X) :
      ∃ a, M.E a (h.space k M.two) ∧ r i a ∧ ∀ c, M.E c (h.space k M.two) → r i c → c = a := by
    obtain ⟨a,b,ha,_,rfl⟩ := h.prod_iff.mp hi
    exact ⟨a,ha,⟨b,rfl⟩,fun _ _ ⟨_,e⟩ => (h.op_inj.mp e).1.symm⟩
  obtain ⟨g,fg,eg⟩ := h.function _ _ r (by unfold r; zf_form) tot
  refine ⟨g,fg,?_⟩
  intro i j a u v
  obtain ⟨hi,_,b,rfl⟩ := (eg _ _).mp u
  obtain ⟨hj,_,c,rfl⟩ := (eg _ _).mp v
  have fb := h.space_iff.mp (h.op_mem.mp hi).2
  have fc := h.space_iff.mp (h.op_mem.mp hj).2
  exact h.op_inj.mpr ⟨rfl,h.fun_ext fb fc (fun _ e => (h.empty e).elim)⟩

private theorem words_step
    (inj : M.Injects g (h.prod (h.space k M.two) (h.space l M.two)) (h.space p M.two)) :
    ∃ f, M.Injects f (h.prod (h.space k M.two) (h.space (M.succ l) M.two))
      (h.space (M.succ p) M.two) := by
  let X := h.prod (h.space k M.two) (h.space (M.succ l) M.two)
  let Y := h.space (M.succ p) M.two
  let r := fun i y => ∃ a b c t v, i = M.op a b ∧ M.E c (h.space l M.two) ∧
    M.Sub c b ∧ M.App b l t ∧ M.App g (M.op a c) v ∧ M.Sub v y ∧ M.App y p t
  have tot (i) (hi : M.E i X) :
      ∃ y, M.E y Y ∧ r i y ∧ ∀ z, M.E z Y → r i z → z = y := by
    obtain ⟨a,b,ha,hb,rfl⟩ := h.prod_iff.mp hi
    have fb := h.space_iff.mp hb
    obtain ⟨c,fc,cb⟩ := h.dyadic_restrict (X := l) (fun _ e => h.succ.mpr (.inl e)) fb
    have hc := h.space_iff.mpr fc
    obtain ⟨t,ht,bt,ut⟩ := fb.2 _ h.ord_next
    obtain ⟨v,hv,gv,uv⟩ := inj.1.2 _ (h.op_mem.mpr ⟨ha,hc⟩)
    have fv := h.space_iff.mp hv
    obtain ⟨y,fy,vy,yt⟩ := h.dprice_append fv ht
    refine ⟨y,h.space_iff.mpr fy,⟨a,b,c,t,v,rfl,hc,cb,bt,gv,vy,yt⟩,?_⟩
    rintro z hz ⟨a',b',c',t',v',e,hc',cb',bt',gv',vz,zt⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    obtain rfl := h.dprice_sub_eq (h.space_iff.mp hc') fc fb cb' cb
    obtain rfl := ut _ bt'
    obtain rfl := uv _ gv'
    exact h.dprice_append_eq (h.space_iff.mp hz) fy fv vz vy zt yt
  obtain ⟨f,ff,ef⟩ := h.function X Y r (by unfold r Sub; zf_form) tot
  refine ⟨f,ff,?_⟩
  intro i j y u w
  obtain ⟨hi,hy,a,b,c,t,v,rfl,hc,cb,bt,gv,vy,yt⟩ := (ef _ _).mp u
  obtain ⟨hj,_,a',b',c',t',v',rfl,_,cb',bt',gv',vy',yt'⟩ := (ef _ _).mp w
  have fy := h.space_iff.mp hy
  have fv := h.space_iff.mp (h.app_mem inj.1 gv).2
  have fv' := h.space_iff.mp (h.app_mem inj.1 gv').2
  obtain rfl := h.dprice_sub_eq fv fv' fy vy vy'
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp (inj.2 _ _ _ gv gv')
  obtain rfl := h.app_unique fy yt yt'
  have fb := h.space_iff.mp (h.op_mem.mp hi).2
  have fb' := h.space_iff.mp (h.op_mem.mp hj).2
  exact h.op_inj.mpr ⟨rfl,h.dprice_append_eq fb fb' (h.space_iff.mp hc) cb cb' bt bt'⟩

/-- Each internal sum of lengths supports an injection of pairs of words
into words of that sum. The induction formula quantifies over the spaces
using their defining membership tests. -/
theorem match_words {k l p : V} (hk : M.E k M.N) (hl : M.E l M.N) (sum : M.AddTrace k l p) :
    ∃ g, M.Injects g (h.prod (h.space k M.two) (h.space l M.two)) (h.space p M.two) := by
  let P := fun l => ∀ p, M.AddTrace k l p → ∀ A B, M.Bits l A → M.Bits p B → M.DPrice k A B
  have form : M.FO P := by
    unfold P AddTrace DPrice Bits Cross Injects IsFun
    zf_form
  have build (l) (a : ∀ p, M.AddTrace k l p → ∃ g, M.Injects g
      (h.prod (h.space k M.two) (h.space l M.two)) (h.space p M.two)) : P l := by
    intro q e A B ca cb
    have eqA : A = h.space l M.two := h.ext fun _ => (ca _).trans h.space_iff.symm
    have eqB : B = h.space q M.two := h.ext fun _ => (cb _).trans h.space_iff.symm
    subst A B
    exact h.dprice_iff.mpr (a q e)
  have zero : P M.zero := by
    apply build
    intro p e
    obtain rfl := h.add_eq hk h.ind.1 e (h.add_peano hk).1
    exact h.words_empty _
  have step (i) (hi : M.E i M.N) (ih : P i) : P (M.succ i) := by
    apply build
    intro p e
    obtain ⟨q,_,eq,_⟩ := h.add_total hk hi
    obtain rfl := h.add_eq hk (h.ind.2 _ hi) e ((h.add_peano hk).2 _ _ hi eq)
    obtain ⟨_,inj⟩ := h.dprice_iff.mp (ih _ eq _ _ (fun _ => h.space_iff) (fun _ => h.space_iff))
    exact h.words_step inj
  exact h.dprice_iff.mp (h.nat_ind P form zero step hl p sum _ _
    (fun _ => h.space_iff) (fun _ => h.space_iff))

end IU872.ZF.Ops.Model
