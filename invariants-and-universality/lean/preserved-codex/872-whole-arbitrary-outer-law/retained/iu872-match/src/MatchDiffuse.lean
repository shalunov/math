import MatchOpen
import DyadicAE

/-!
A prescribed tape occurs on a fixed row only on a null set. At precision
k, overwrite the first k coordinates of that row with the price word.
The cylinder condition recovers the overwritten bits. All coordinates
and all windows are internal to the structure.
-/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {I i t k L a b p F : V}
set_option maxHeartbeats 2000000

private def RowWrite (M : Ops V) (i k p a b : V) : Prop :=
  (∀ j, M.E j k → ∀ v, M.App b (M.op i j) v ↔ M.App p j v) ∧
  ∀ c, (¬ ∃ j, M.E j k ∧ c = M.op i j) → ∀ v, M.App b c v ↔ M.App a c v

include h in
private theorem row_write (room : ∀ j, M.E j k → M.E (M.op i j) L)
    (fp : M.IsFun p k M.two) (fa : M.IsFun a L M.two) :
    ∃ b, M.IsFun b L M.two ∧ RowWrite M i k p a b := by
  let R := fun c v => (∃ j, M.E j k ∧ c = M.op i j ∧ M.App p j v) ∨
    (¬ ∃ j, M.E j k ∧ c = M.op i j) ∧ M.App a c v
  have write {j v} (hj : M.E j k) : R (M.op i j) v ↔ M.App p j v := by
    constructor
    · rintro (⟨l,_,eq,pv⟩|⟨n,_⟩)
      · exact (h.op_inj.mp eq).2.symm ▸ pv
      · exact (n ⟨j,hj,rfl⟩).elim
    · exact fun pv => .inl ⟨j,hj,rfl,pv⟩
  have stay {c v} (n : ¬ ∃ j, M.E j k ∧ c = M.op i j) : R c v ↔ M.App a c v := by
    constructor
    · rintro (⟨j,hj,e,_⟩|⟨_,av⟩)
      · exact (n ⟨j,hj,e⟩).elim
      · exact av
    · exact fun av => .inr ⟨n,av⟩
  have tot (c) (hc : M.E c L) : ∃ v, M.E v M.two ∧ R c v ∧
      ∀ w, M.E w M.two → R c w → w = v := by
    by_cases m : ∃ j, M.E j k ∧ c = M.op i j
    · obtain ⟨j,hj,rfl⟩ := m
      obtain ⟨v,hv,pv,u⟩ := fp.2 _ hj
      exact ⟨v,hv,(write hj).mpr pv,fun _ _ w => u _ ((write hj).mp w)⟩
    · obtain ⟨v,hv,av,u⟩ := fa.2 _ hc
      exact ⟨v,hv,(stay m).mpr av,fun _ _ w => u _ ((stay m).mp w)⟩
  obtain ⟨b,fb,eb⟩ := h.function _ _ R (by unfold R; zf_form) tot
  refine ⟨b,fb,?_,?_⟩
  · intro j hj v
    exact ⟨fun bv => (write hj).mp ((eb _ _).mp bv).2.2,fun pv =>
      (eb _ _).mpr ⟨room _ hj,(h.app_mem fp pv).2,(write hj).mpr pv⟩⟩
  · intro c n v
    exact ⟨fun bv => (stay n).mp ((eb _ _).mp bv).2.2,fun av =>
      (eb _ _).mpr ⟨(h.app_mem fa av).1,(h.app_mem fa av).2,(stay n).mpr av⟩⟩

private theorem row_price (room : ∀ j, M.E j k → M.E (M.op i j) L)
    (ht : M.E t h.tape) (sub : M.Sub F (h.space L M.two))
    (pin : ∀ a, M.E a F → ∀ j, M.E j k → ∀ v, M.App a (M.op i j) v → M.App t j v) :
    M.DPrice k F (h.space L M.two) := by
  let R := fun x b => ∃ p a, x = M.op p a ∧ RowWrite M i k p a b
  have tot (x) (hx : M.E x (h.prod (h.space k M.two) F)) :
      ∃ b, M.E b (h.space L M.two) ∧ R x b ∧
        ∀ b', M.E b' (h.space L M.two) → R x b' → b' = b := by
    obtain ⟨p,a,hp,ha,rfl⟩ := h.prod_iff.mp hx
    obtain ⟨b,fb,u⟩ := h.row_write room (h.space_iff.mp hp) (h.space_iff.mp (sub _ ha))
    refine ⟨b,h.space_iff.mpr fb,⟨p,a,rfl,u⟩,?_⟩
    rintro b' hb' ⟨p',a',e,u'⟩
    obtain ⟨ep,ea⟩ := h.op_inj.mp e
    subst p' a'
    apply h.fun_ext (h.space_iff.mp hb') fb
    intro c _ v bv
    by_cases m : ∃ j, M.E j k ∧ c = M.op i j
    · obtain ⟨j,hj,rfl⟩ := m
      exact (u.1 j hj v).mpr ((u'.1 j hj v).mp bv)
    · exact (u.2 c m v).mpr ((u'.2 c m v).mp bv)
  obtain ⟨g,fg,eg⟩ := h.function _ _ R (by unfold R RowWrite; zf_form) tot
  refine h.dprice_iff.mpr ⟨g,fg,?_⟩
  intro x y b xb yb
  obtain ⟨hx,_,p,a,rfl,u⟩ := (eg _ _).mp xb
  obtain ⟨hy,_,p',a',rfl,u'⟩ := (eg _ _).mp yb
  obtain ⟨hp,ha⟩ := h.op_mem.mp hx
  obtain ⟨hp',ha'⟩ := h.op_mem.mp hy
  apply h.op_inj.mpr
  constructor
  · apply h.fun_ext (h.space_iff.mp hp) (h.space_iff.mp hp')
    exact fun j hj v pv => (u'.1 j hj v).mp ((u.1 j hj v).mpr pv)
  · have fa' := h.space_iff.mp (sub _ ha')
    apply h.fun_ext (h.space_iff.mp (sub _ ha)) fa'
    intro c hc v av
    by_cases m : ∃ j, M.E j k ∧ c = M.op i j
    · obtain ⟨j,hj,rfl⟩ := m
      obtain ⟨w,_,aw,_⟩ := fa'.2 _ hc
      have eq := h.app_unique (h.space_iff.mp ht) (pin _ ha' _ hj _ aw) (pin _ ha _ hj _ av)
      exact eq ▸ aw
    · exact (u'.2 c m v).mp ((u.2 c m v).mpr av)

/-- At each internal precision k the cylinder where row i begins like t
is an open cover of the equality event, of price at least k. -/
theorem match_diffuse {I i t : V} (si : M.Sub I M.N) (hi : M.E i I) (ht : M.E t h.tape) :
    M.AE I (h.space I h.tape) (fun x => ¬ M.App x.val i t) := by
  intro k hk
  let R := h.space I h.tape
  let same := fun x => ∀ y, M.App x i y → ∀ j, M.E j k → ∀ v, M.App y j v → M.App t j v
  obtain ⟨O,eo⟩ := h.sep R same (by unfold same; zf_form)
  obtain ⟨n,hn,kn,ip⟩ := h.take_max hk (h.ind.2 _ (si _ hi))
  have ni := ip i h.ord_next
  refine ⟨O,⟨⟨fun _ xo => ((eo _).mp xo).1,?_⟩,h.cheap_iff.mpr ?_⟩,?_⟩
  · intro x xo
    obtain ⟨hx,xt⟩ := (eo _).mp xo
    obtain ⟨y,_,xy,_⟩ := (h.space_iff.mp hx).2 _ hi
    obtain ⟨K,a,ck,fa,ax,near⟩ := h.take_window si hx hn
    refine ⟨n,K,a,hn,ck,fa,ax,?_⟩
    intro w hw aw
    refine (eo _).mpr ⟨hw,?_⟩
    intro z wz j hj v zv
    exact xt _ xy j hj _ ((near w hw aw i j hi ni (kn _ hj) y z xy wz v).mpr zv)
  · intro d hd K ck B bank
    obtain ⟨m,hm,dm,nm⟩ := h.take_max hd hn
    obtain ⟨L,cl⟩ := h.cells_exist I m
    obtain ⟨F,large⟩ := h.inside_exists (h.space L M.two) R O
    have inc : M.Sub K L := by
      intro c hc
      obtain ⟨r,j,hr,rd,jd,rfl⟩ := (ck _).mp hc
      exact (cl _).mpr ⟨r,j,hr,dm _ rd,dm _ jd,rfl⟩
    have room (j) (hj : M.E j k) : M.E (M.op i j) L :=
      (cl _).mpr ⟨i,j,hi,nm _ ni,nm _ (kn _ hj),rfl⟩
    have pin (a) (ha : M.E a F) (j) (hj : M.E j k) (v) (av : M.App a (M.op i j) v) :
        M.App t j v := by
      obtain ⟨hs,inside⟩ := (large _).mp ha
      obtain ⟨z,hz,az⟩ := h.extend_cell hm cl (h.space_iff.mp hs)
      obtain ⟨u,zu,uv⟩ := az i j v av
      exact ((eo _).mp (inside _ hz az)).2 _ zu j hj _ uv
    have price := h.row_price room ht (fun _ a => ((large _).mp a).1) pin
    refine h.dyadic_pullback (h.df_cells hd ck) (h.df_cells hm cl) inc
      (fun _ a => ((bank _).mp a).1) ?_ price
    intro a b ha fb ab
    refine (large _).mpr ⟨h.space_iff.mpr fb,?_⟩
    intro z hz bz
    exact ((bank _).mp ha).2 z hz (fun r j v av => bz r j v (ab _ av))
  · intro x
    by_cases a : M.App x.val i t
    · refine .inr ((eo _).mpr ⟨x.property,?_⟩)
      intro y xy j _ v yv
      exact h.app_unique (h.space_iff.mp x.property) xy a ▸ yv
    · exact .inl a

end IU872.ZF.Ops.Model
