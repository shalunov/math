import CollapseTruth16410

/-! A bounded elementary hull and transitive image for the subset problem.
The image and ordinal trace are actual internal sets. Identification of
this image with a constructible level is a separate assertion. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5200000
noncomputable section
namespace IU16410.Construct.Condense
open ZFCModel Stage
variable {M : ZFCModel.{0}} {H D R F G A B S T x y t : M.obj}

def NoLast (M : ZFCModel.{0}) (i : M.obj) : Prop :=
  ∀ j, M.mem j i → ∃ k, M.mem k i ∧ M.mem j k

structure HullImage (M : ZFCModel.{0}) (t x A H T F R i : M.obj) : Prop where
  ambient : M.isTrans A
  skolem : Skolem M A H T
  elementary : Elementary M H A
  inc : M.sub t H
  card_mem : M.mem t H
  subset_mem : M.mem x H
  bounded : M.AtMost H t
  work_bound : M.AtMost T t
  collapse : Collapse M H F R
  transitive : M.isTrans R
  fix_pts : ∀ j, M.mem j t → M.ev F j = j
  fix_card : M.ev F t = t
  fix_subset : M.ev F x = x
  card_image : M.mem t R
  subset_image : M.mem x R
  height : M.Ordinal i
  trace : ∀ j, M.mem j i ↔ M.mem j R ∧ M.Ordinal j
  card_below : M.mem t i
  embedding : M.AtMost i H
  height_bound : M.AtMost i t
  satisfaction : ∀ p e, (∀ j, M.mem (e j) H) →
    (relHolds M R (fun j => M.ev F (e j)) p ↔ relHolds M A e p)

theorem hull_image (ht : M.InfiniteCard t) (hx : M.sub x t)
    (tr : M.isTrans A) (ta : M.mem t A) (xa : M.mem x A) :
    ∃ H T F R i, HullImage M t x A H T F R i := by
  let B := join M t (join M (M.singleton t) (M.singleton x))
  have sub : M.sub B A := by
    intro y h
    rcases (join_iff M _ _ _).mp h with e|e
    · exact tr _ ta _ e
    rcases (join_iff M _ _ _).mp e with q|q
    · rw [(M.singleton_iff_mem _ _).mp q]; exact ta
    rw [(M.singleton_iff_mem _ _).mp q]; exact xa
  have tb : M.mem t B := (join_iff M _ _ _).mpr (.inr ((join_iff M _ _ _).mpr
    (.inl ((M.singleton_iff_mem _ _).mpr rfl))))
  have xb : M.mem x B := (join_iff M _ _ _).mpr (.inr ((join_iff M _ _ _).mpr
    (.inr ((M.singleton_iff_mem _ _).mpr rfl))))
  have size : M.AtMost B t := join_bound ht (M.refl_bound _)
    (join_bound ht (finite_low (M.finite_single _) ht) (finite_low (M.finite_single _) ht))
  obtain ⟨H,T,h,s,u,v⟩ := skolem_exists ht sub tb size
  have inc : M.sub t H := fun _ m => s _ ((join_iff M _ _ _).mpr (.inl m))
  obtain ⟨F,R,c⟩ := collapse_exists (h.elementary.extensional tr h.inside)
  obtain ⟨i,o,b,d⟩ := c.ordinal_trace
  have pt := c.fixes_subsets ht.1.1.1 inc (s _ tb) (fun _ m => m)
  have px := c.fixes_subsets ht.1.1.1 inc (s _ xb) hx
  have mt := (c.range_iff t).mpr ⟨t,s _ tb,pt⟩
  have mx := (c.range_iff x).mpr ⟨x,s _ xb,px⟩
  exact ⟨H,T,F,R,i,tr,h,h.elementary,inc,s _ tb,s _ xb,u,v,c,c.transitive,
    fun j m => c.fixes_subsets ht.1.1.1 inc (inc j m) (ht.1.1.1 j m),pt,px,mt,mx,
    o,d,(d t).mpr ⟨mt,ht.1.1⟩,b,ZFCModel.trans b u,c.elementary_image h.elementary⟩

/-- Every actual subset has a bounded collapse in a transitive set
structure containing the seed. No constructibility hypothesis is used. -/
theorem power_hull (ht : M.InfiniteCard t) (hx : M.sub x t) :
    ∃ H T F R i, HullImage M t x (M.power t) H T F R i := by
  apply hull_image ht hx
  · intro a ha y hy
    exact (M.laws.power_spec _ _).mpr (ht.1.1.1 _ ((M.laws.power_spec _ _).mp ha _ hy))
  · exact (M.laws.power_spec _ _).mpr fun _ m => m
  exact (M.laws.power_spec _ _).mpr hx

theorem limit_reflection (ht : M.InfiniteCard t) (hx : InL M x) (p : Formula) :
    ∃ a, M.Ordinal a ∧ NoLast M a ∧ M.mem t (L M a) ∧ M.mem x (L M a) ∧
      ∀ e, (∀ j, M.mem (e j) (L M a)) → (relHolds M (L M a) e p ↔ sat M e p) := by
  obtain ⟨u,o,ut⟩ := inL_ordinal ht.1.1
  obtain ⟨v,r,vx⟩ := hx
  obtain ⟨b,w,sub1,sub2⟩ := larger o r
  obtain ⟨S,bs,os,c⟩ := bounds_orbit w p
  have sub : M.sub b (M.sUnion S) := fun _ m => (M.laws.union_spec _ _).mpr ⟨b,bs,m⟩
  refine ⟨_,union_ord os,?_,L_subset o (union_ord os) (fun _ m => sub _ (sub1 _ m)) _ ut,
    L_subset r (union_ord os) (fun _ m => sub _ (sub2 _ m)) _ vx,reflect_at os p c⟩
  intro j hj
  obtain ⟨k,hk,jk⟩ := (M.laws.union_spec _ _).mp hj
  obtain ⟨l,hl,kl,_⟩ := c k hk
  exact ⟨k,(M.laws.union_spec _ _).mpr ⟨l,hl,kl⟩,jk⟩

theorem HullImage.level_trace {a i} (h : HullImage M t x (L M a) H T F R i)
    (o : M.Ordinal a) (w : NoLast M a) :
    NoLast M i ∧ ∀ j, M.mem j i ↔ ∃ b, M.mem b H ∧ M.mem b a ∧ M.ev F b = j := by
  have read (j) : M.mem j i ↔ ∃ b, M.mem b H ∧ M.mem b a ∧ M.ev F b = j := by
    rw [h.trace]
    constructor
    · rintro ⟨m,v⟩
      obtain ⟨b,hb,rfl⟩ := (h.collapse.range_iff _).mp m
      have ob := (h.collapse.ordinal_iff h.elementary h.ambient h.skolem.inside hb).mp v
      exact ⟨b,hb,(ordinals_at o b).mpr ⟨h.skolem.inside _ hb,ob⟩,rfl⟩
    rintro ⟨b,hb,m,rfl⟩
    exact ⟨ev_mem h.collapse.graph hb,
      (h.collapse.ordinal_iff h.elementary h.ambient h.skolem.inside hb).mpr (ord_mem o m)⟩
  refine ⟨?_,read⟩
  intro j hj
  obtain ⟨b,hb,ba,rfl⟩ := (read _).mp hj
  obtain ⟨k,ka,bk⟩ := w b ba
  obtain ⟨d,hd,od,bd⟩ := h.elementary.higher h.ambient h.skolem.inside hb
    ⟨k,((ordinals_at o k).mp ka).1,ord_mem o ka,bk⟩
  exact ⟨_,(read _).mpr ⟨d,hd,(ordinals_at o d).mpr ⟨h.skolem.inside _ hd,od⟩,rfl⟩,
    (h.collapse.mem_iff hb hd).mpr bd⟩

/-- The reflection formula can be any formula of the membership language.
The hypothesis InL is local to the chosen subset of the cardinal. -/
theorem reflected_collapse (ht : M.InfiniteCard t) (hx : M.sub x t)
    (inL : InL M x) (p : Formula) :
    ∃ a H T F R i, M.Ordinal a ∧ NoLast M a ∧ HullImage M t x (L M a) H T F R i ∧
      NoLast M i ∧ (∀ j, M.mem j i ↔ ∃ b, M.mem b H ∧ M.mem b a ∧ M.ev F b = j) ∧
      ∀ e, (∀ j, M.mem (e j) H) → (relHolds M R (fun j => M.ev F (e j)) p ↔ sat M e p) := by
  obtain ⟨a,o,w,ta,xa,eq⟩ := limit_reflection ht inL p
  obtain ⟨H,T,F,R,i,h⟩ := hull_image ht hx (L_trans o) ta xa
  obtain ⟨m,d⟩ := h.level_trace o w
  exact ⟨a,H,T,F,R,i,o,w,h,m,d,fun e u => (h.satisfaction p e u).trans
    (eq e fun j => h.skolem.inside _ (u j))⟩

end IU16410.Construct.Condense
