import SharpActualEMWindow
import SharpActualEMBoundedEmbedding
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 27000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {j X θ H : V.obj}

private theorem emSplitUnique (oj : V.Ordinal j) (sub : V.sub X j)
    (h : SharpEMInitialOrderGraph V X θ H) {a b t : V.obj}
    (at' : V.atPair H a t) (bt : V.atPair H b t) : a = b := by
  rcases oj.2.2 _ _ (sub _ (sharp_em_initial_order_fields h at').1)
      (sub _ (sharp_em_initial_order_fields h bt).1) with eq|ab|ba
  · exact eq
  · exact (IU16410.not_self V _ ((h.order _ _ _ _ at' bt).mp ab)).elim
  · exact (IU16410.not_self V _ ((h.order _ _ _ _ bt at').mp ba)).elim

/-- Read an initial comparison backwards once its ordinal side is full. -/
private theorem emSplitRead (ot : V.Ordinal θ) (h : SharpEMInitialOrderGraph V X θ H)
    (ran : ∀ r, V.mem r θ → ∃ a, V.atPair H a r) :
    ∃ F, V.Map F θ X ∧ V.InjOn F θ ∧ (∀ r, V.mem r θ → V.atPair H (V.app F r) r) ∧
      ∀ l r, V.mem l θ → V.mem r θ → V.mem l r → V.mem (V.app F l) (V.app F r) := by
  obtain ⟨R,rel⟩ := V.relate θ X (V.env H) (fun s => V.atPair (s 2) (s 1) (s 0)) (by int16410)
  change V.Rel θ X R (fun r a => V.atPair H a r) at rel
  obtain ⟨F,fm,read⟩ := IU16410.ZFCModel.select rel (fun r rt => by
    obtain ⟨a,ar⟩ := ran r rt
    exact ⟨a,(sharp_em_initial_order_fields h ar).1,ar⟩)
  refine ⟨F,fm,?_,read,fun l r lt rt => (h.order _ _ _ _ (read _ lt) (read _ rt)).mpr⟩
  intro l r lt rt eq
  exact sharp_em_initial_order_common_domain ot h h (read _ lt) (eq.symm ▸ read _ rt)

/-- Compare an initial segment with δ, then compare its complement
with d. If the second graph covered the complement, the two graphs
with distinct tags would code all of X into a single fixed set. -/
theorem sharp_actual_em_split {V : ZFCModel.{0}} {δ d : V.obj}
    (od : V.Ordinal δ) (oe : V.Ordinal d) :
    ∃ N, ∀ X j, V.Ordinal j → V.sub X j → (¬ V.AtMost X N) →
      ∃ Y Z, V.sub Y X ∧ V.AtMost δ Y ∧ V.Map Z d X ∧
        (∀ l r, V.mem l d → V.mem r d → V.mem l r → V.mem (V.app Z l) (V.app Z r)) ∧
        ∀ y l, V.mem y Y → V.mem l d → V.mem y (V.app Z l) := by
  let one := V.succ V.empty
  have ne : one ≠ V.empty := V.succ_ne _
  let tags := V.pair V.empty one
  let values := V.sUnion (V.pair δ d)
  obtain ⟨N,prod⟩ := V.cartesian tags values
  refine ⟨N,?_⟩
  intro X j oj xj large
  obtain ⟨H,h,mh⟩ := sharp_em_initial_order_graph_maximal xj oj od
  obtain ⟨Y,hy⟩ := V.cut X (V.env H) (fun s => ∃ r, V.atPair (s 1) (s 0) r) (by int16410)
  change ∀ y, V.mem y Y ↔ V.mem y X ∧ ∃ r, V.atPair H y r at hy
  obtain ⟨D,hd⟩ := V.cut X (V.env Y) (fun s => ¬ V.mem (s 0) (s 1)) (by int16410)
  change ∀ x, V.mem x D ↔ V.mem x X ∧ ¬ V.mem x Y at hd
  have dx : V.sub D X := fun x hd' => ((hd x).mp hd').1
  have dj : V.sub D j := fun x hd' => xj _ (dx x hd')
  obtain ⟨Q,q,mq⟩ := sharp_em_initial_order_graph_maximal dj oj oe
  have gap : ¬ ∀ x, V.mem x D → ∃ r, V.atPair Q x r := by
    intro dom
    apply large
    obtain ⟨R,rel⟩ := V.relate X N (push H (push Q (push V.empty (V.env one))))
      (fun s => (∃ r, V.atPair (s 2) (s 0) r ∧ s 1 = V.ordered (s 4) r) ∨
                (∃ r, V.atPair (s 3) (s 0) r ∧ s 1 = V.ordered (s 5) r)) (by int16410)
    change V.Rel X N R (fun x z => (∃ r, V.atPair H x r ∧ z = V.ordered V.empty r) ∨
      (∃ r, V.atPair Q x r ∧ z = V.ordered one r)) at rel
    apply disjoint_codes rel
    · intro x xx
      by_cases xy : V.mem x Y
      · obtain ⟨_,r,xr⟩ := (hy _).mp xy
        have rv : V.mem r values := (V.laws.union_spec _ _).mpr
          ⟨δ,(V.laws.pair_spec _ _ _).mpr (.inl rfl),(sharp_em_initial_order_fields h xr).2⟩
        exact ⟨_,(prod _).mpr ⟨_,_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),rv,rfl⟩,
          .inl ⟨r,xr,rfl⟩⟩
      · obtain ⟨r,xr⟩ := dom x ((hd _).mpr ⟨xx,xy⟩)
        have rv : V.mem r values := (V.laws.union_spec _ _).mpr
          ⟨d,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(sharp_em_initial_order_fields q xr).2⟩
        exact ⟨_,(prod _).mpr ⟨_,_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),rv,rfl⟩,
          .inr ⟨r,xr,rfl⟩⟩
    · intro a b p _ _ _ ap bp
      rcases ap with ⟨r,ar,rfl⟩|⟨r,ar,rfl⟩ <;> rcases bp with ⟨s,bs,e⟩|⟨s,bs,e⟩
      · obtain ⟨_,rfl⟩ := ordered_inj (M := V) e
        exact emSplitUnique oj xj h ar bs
      · exact (ne (ordered_inj (M := V) e).1.symm).elim
      · exact (ne (ordered_inj (M := V) e).1).elim
      · obtain ⟨_,rfl⟩ := ordered_inj (M := V) e
        exact emSplitUnique oj dj q ar bs
  have first : ¬ ∀ x, V.mem x X → ∃ r, V.atPair H x r := by
    intro dom
    apply gap
    intro x xd
    obtain ⟨xx,ny⟩ := (hd _).mp xd
    exact (ny ((hy _).mpr ⟨xx,dom _ xx⟩)).elim
  obtain ⟨F,fm,fi,fr,_⟩ := emSplitRead od h
    ((sharp_em_initial_order_total_side xj oj od h mh).resolve_left first)
  obtain ⟨Z,zm,_,_,inc⟩ := emSplitRead oe q
    ((sharp_em_initial_order_total_side dj oj oe q mq).resolve_left gap)
  have fy : V.Map F δ Y := ⟨fm.1,fun r hr =>
    ⟨(hy _).mpr ⟨(fm.2 _ hr).1,_,fr _ hr⟩,(fm.2 _ hr).2⟩⟩
  have zx : V.Map Z d X := ⟨zm.1,fun l hl =>
    ⟨dx _ (zm.2 _ hl).1,(zm.2 _ hl).2⟩⟩
  refine ⟨Y,Z,fun y yy => ((hy _).mp yy).1,⟨F,fy,fi⟩,zx,inc,?_⟩
  intro y l yy ld
  obtain ⟨yx,r,yr⟩ := (hy _).mp yy
  obtain ⟨lx,ny⟩ := (hd _).mp (zm.2 _ ld).1
  rcases oj.2.2 _ _ (xj _ yx) (xj _ lx) with eq|lt|gt
  · exact (ny (eq ▸ yy)).elim
  · exact lt
  · exact (ny ((hy _).mpr ⟨lx,h.downA _ _ yr _ lx gt⟩)).elim

end IU13B2.Dyadic.InternalTree.Loom
