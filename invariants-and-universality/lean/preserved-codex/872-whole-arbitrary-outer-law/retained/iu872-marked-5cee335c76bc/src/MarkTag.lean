import MarkGraph
import MarkHalves
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 4800000
noncomputable section
open ArrayData
variable {D q L b f g W F R P A B C X Y H G J U S T : V}
variable {i j k n m l a x y z t r u v w s p e : V}

/-- One unary mark, including a possibly nonstandard internal index. -/
def MarkTag (i t : V) := M.E i M.N ∧ M.E t h.tape ∧
  ∀ n, M.E n M.N → (n = i → M.App t n (M.succ M.zero)) ∧ (n ≠ i → M.App t n M.zero)

theorem mark_tag_exists (hi : M.E i M.N) (o : V) :
    ∃ t, h.MarkTag i t ∧ h.TuringLe t o := by
  let a : BN M := ⟨i,hi⟩
  let e := h.brEqual (BR.I h o) (h.brK o a)
  let r := e.test (BR.Z h o) ((BR.S h o).comp (BR.Z h o))
  have eq (b : BN M) : e b ≠ h.bz ↔ b = a := by
    unfold e
    rw [h.br_equal, BR.ii, h.brK_app]
  have one (b : BN M) (w : b = a) : r b = h.bs h.bz :=
    (h.br_test_iff _ _ _ _ _).mpr (.inr ⟨(eq b).mpr w,by simp⟩)
  have zero (b : BN M) (w : b ≠ a) : r b = h.bz :=
    (h.br_test_iff _ _ _ _ _).mpr (.inl ⟨Classical.byContradiction (fun m => w ((eq b).mp m)),by simp⟩)
  have bit (b : BN M) : M.E (r b).val M.two := by
    by_cases w : b = a
    · rw [one b w]; exact h.one_bit
    · rw [zero b w]; exact h.zero_bit
  refine ⟨r.g,⟨hi,h.space_iff.mpr ⟨?_,?_⟩,?_⟩,r.rt.2⟩
  · intro z hz
    obtain ⟨n,v,hn,_,rfl⟩ := r.rt.1.1 z hz
    exact ⟨n,v,hn,(h.app_unique r.rt.1 (r.app ⟨n,hn⟩) hz) ▸ bit ⟨n,hn⟩,rfl⟩
  · intro n hn
    exact ⟨_,bit ⟨n,hn⟩,r.app ⟨n,hn⟩,fun _ x => h.app_unique r.rt.1 x (r.app ⟨n,hn⟩)⟩
  · intro n hn
    have t := r.app ⟨n,hn⟩
    constructor
    · intro w
      rw [one _ (Subtype.ext w)] at t
      exact t
    · intro w
      rw [zero _ (fun x => w (congrArg Subtype.val x))] at t
      exact t

theorem mark_tag_det (a : h.MarkTag i t) (b : h.MarkTag i u) : t = u := by
  apply h.fun_ext (h.space_iff.mp a.2.1) (h.space_iff.mp b.2.1)
  intro n hn y ny
  by_cases e : n = i
  · rw [h.app_unique (h.space_iff.mp a.2.1) ny ((a.2.2 _ hn).1 e)]
    exact (b.2.2 _ hn).1 e
  · rw [h.app_unique (h.space_iff.mp a.2.1) ny ((a.2.2 _ hn).2 e)]
    exact (b.2.2 _ hn).2 e

/-- A marked tape with an independently readable tag column. -/
def MarkRecord (i u r : V) := M.E u h.tape ∧ M.E r h.tape ∧
  ∃ t, h.MarkTag i t ∧ M.Flattens t u r

theorem mark_record_exists (hi : M.E i M.N) (hu : M.E u h.tape) :
    ∃ r, h.MarkRecord i u r := by
  obtain ⟨t,ht,_⟩ := h.mark_tag_exists hi u
  obtain ⟨r,hr,eq⟩ := h.join_tapes ht.2.1 hu
  exact ⟨r,hu,hr,t,ht,eq⟩

theorem mark_record_det (a : h.MarkRecord i u r) (b : h.MarkRecord i u s) : r = s := by
  obtain ⟨_,hr,t,ht,a⟩ := a
  obtain ⟨_,hs,v,hv,b⟩ := b
  obtain rfl := h.mark_tag_det ht hv
  exact h.flat_unique (h.tape_sub _ hr) (h.tape_sub _ hs) a b

theorem mark_record_inj (a : h.MarkRecord i u r) (b : h.MarkRecord j v r) :
    i = j ∧ u = v := by
  obtain ⟨hu,_,t,ht,a⟩ := a
  obtain ⟨hv,_,w,hw,b⟩ := b
  obtain ⟨rfl,rfl⟩ := h.split_unique (h.tape_sub _ ht.2.1) (h.tape_sub _ hw.2.1)
    (h.tape_sub _ hu) (h.tape_sub _ hv) a b
  refine ⟨Classical.byContradiction (fun e => ?_),rfl⟩
  exact h.succ_ne_zero (h.app_unique (h.space_iff.mp ht.2.1)
    ((ht.2.2 _ ht.1).1 rfl) ((hw.2.2 _ ht.1).2 e))

theorem mark_record_same (a : h.MarkRecord i u r) : h.SameDegree r u := by
  obtain ⟨hu,hr,t,ht,a⟩ := a
  obtain ⟨w,hw,l⟩ := h.mark_tag_exists ht.1 u
  obtain rfl := h.mark_tag_det ht hw
  exact ⟨h.join_le ht.2.1 hu hr a l (h.turing_refl u),(h.join_proj ht.2.1 hu hr a).2⟩

structure TaggedRoster (W P H : V) : Prop where
  ff : M.IsFun H (h.prod W M.N) h.tape
  at_pair : ∀ x i r, M.App H (M.op x i) r ↔ ∃ u, M.App P (M.op x i) u ∧ h.MarkRecord i u r

theorem tagged_roster (p : h.Marked W F P) : ∃ H, h.TaggedRoster W P H := by
  let pred := fun a r => ∃ x i u, a = M.op x i ∧ M.App P a u ∧ h.MarkRecord i u r
  obtain ⟨H,ff,app⟩ := h.function (h.prod W M.N) h.tape pred
    (by unfold pred MarkRecord MarkTag; zf_form) (by
      intro a ha
      obtain ⟨u,hu,au,un⟩ := p.ff.2 _ ha
      obtain ⟨x,i,hx,hi,rfl⟩ := h.prod_iff.mp ha
      obtain ⟨r,hr⟩ := h.mark_record_exists hi hu
      refine ⟨r,hr.2.1,⟨x,i,u,rfl,au,hr⟩,?_⟩
      rintro s _ ⟨z,j,v,e,av,hs⟩
      obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
      obtain rfl := un _ av
      exact h.mark_record_det hs hr)
  refine ⟨H,ff,fun x i r => ?_⟩
  rw [app]
  constructor
  · rintro ⟨_,_,z,j,u,e,a,b⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    exact ⟨u,a,b⟩
  · rintro ⟨u,a,b⟩
    exact ⟨(h.app_mem p.ff a).1,b.2.1,x,i,u,rfl,a,b⟩

end
end IU872.ZF.Ops.Model
