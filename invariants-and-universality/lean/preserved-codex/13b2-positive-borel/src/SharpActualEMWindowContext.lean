import SharpActualEMWindow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 27000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {d Z U f δ X L : V.obj}

/-- Each row extends the original map Z with a single varying entry at d.
The domain d is an arbitrary set. -/
private theorem windowRows (zm : V.Map Z d U) (fm : V.Map f δ X) (xu : V.sub X U) :
    ∃ H D, V.Map H δ D ∧ ∀ r, V.mem r δ →
      V.Map (V.app H r) (V.succ d) U ∧ V.app (V.app H r) d = V.app f r ∧
      ∀ l, V.mem l d → V.app (V.app H r) l = V.app Z l := by
  obtain ⟨D,stock⟩ := V.map_space (V.succ d) U
  obtain ⟨R,rel⟩ := V.relate δ D (push f (push d (V.env Z))) (fun s =>
    (∀ x, V.atPair (s 2) (s 0) x → V.atPair (s 1) (s 3) x) ∧
      ∀ l y, V.atPair (s 4) l y → V.atPair (s 1) l y) (by int16410)
  change V.Rel δ D R (fun r t => (∀ x, V.atPair f r x → V.atPair t d x) ∧
    ∀ l y, V.atPair Z l y → V.atPair t l y) at rel
  obtain ⟨H,hm,read⟩ := select rel (fun r rd => by
    obtain ⟨t,tm,graph,_⟩ := sharp_actual_ordinal_map_append zm (xu _ (fm.2 _ rd).1)
    exact ⟨t,(stock _).mpr tm,fun x rx => (graph _ _).mpr (.inr ⟨rfl,(map_at fm rx).symm⟩),
      fun l y ly => (graph _ _).mpr (.inl ly)⟩)
  refine ⟨H,D,hm,fun r rd => ?_⟩
  have tm := (stock _).mp (hm.2 _ rd).1
  exact ⟨tm,map_at tm ((read _ rd).1 _ (fm.2 _ rd).2),
    fun l ld => map_at tm ((read _ rd).2 _ _ (zm.2 _ ld).2)⟩

private theorem windowImage {A : V.obj} (fm : V.Map f δ X) (inj : V.InjOn f δ)
    (sub : V.sub A δ) (large : ¬ V.AtMost A L) :
    ∃ Y, V.sub Y X ∧ (¬ V.AtMost Y L) ∧ ∀ x, V.mem x Y → ∃ r, V.mem r A ∧ V.app f r = x := by
  obtain ⟨Y,read⟩ := V.cut X (push A (V.env f))
    (fun u => ∃ r, V.mem r (u 1) ∧ V.atPair (u 2) r (u 0)) (by int16410)
  change ∀ x, V.mem x Y ↔ V.mem x X ∧ ∃ r, V.mem r A ∧ V.atPair f r x at read
  have ay : V.AtMost A Y := by
    obtain ⟨R,rel⟩ := V.relate A Y (V.env f) (fun w => V.atPair (w 2) (w 0) (w 1)) (by int16410)
    change V.Rel A Y R (V.atPair f) at rel
    refine disjoint_codes rel (fun r ra => ?_) (fun r t x ra ta _ rx tx =>
      inj _ _ (sub _ ra) (sub _ ta) ((map_at fm rx).trans (map_at fm tx).symm))
    obtain ⟨xx,rx⟩ := fm.2 _ (sub _ ra)
    exact ⟨_,(read _).mpr ⟨xx,r,ra,rx⟩,rx⟩
  refine ⟨Y,fun _ xy => ((read _).mp xy).1,fun yl => large (IU16410.ZFCModel.trans ay yl),?_⟩
  intro x xy
  obtain ⟨r,ra,rx⟩ := ((read _).mp xy).2
  exact ⟨r,ra,map_at fm rx⟩

/-- Choose the threshold before the cut and before the fixed list of
names. Its domain need not be finite or even an ordinal. -/
theorem sharp_actual_em_window_context (V : ZFCModel.{0}) (A b d L : V.obj) :
    ∃ δ, V.Ordinal δ ∧ ∀ j U O C E S, sharpEMCutFrame V A j U O C E S →
      V.mem A U → V.mem b U → ∀ X Z, V.sub X U → V.AtMost δ X → V.Map Z d U →
      ∃ Y, V.sub Y X ∧ (¬ V.AtMost Y L) ∧
        ∀ x y, V.mem x Y → V.mem y Y → sharpEMWindowChange V A b x y d Z U C S := by
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  obtain ⟨δ,od,rep⟩ := sharp_actual_em_tuple_repeat V A b (V.succ d) G.C L
  refine ⟨δ,od,fun j U O C E S cut au bu X Z xu big zm => ?_⟩
  obtain ⟨f,fm,inj⟩ := big
  obtain ⟨H,D,hm,read⟩ := windowRows zm fm xu
  obtain ⟨_,levels,last⟩ := sharp_actual_em_order_last cut.1.2
  have tr := (sharp_actual_em_history_stages cut.1.1 levels j
    ((V.mem_succ _ _).mpr (.inr rfl)) U last).1
  obtain ⟨T,W,large,cls⟩ := rep U S H D tr au bu hm (fun _ rd => (read _ rd).1)
  obtain ⟨Y,yx,size,image⟩ := windowImage fm inj (fun _ rw => (cls _ rw).1) large
  refine ⟨Y,yx,size,fun x y xy yy => ?_⟩
  obtain ⟨r,rw,rfl⟩ := image _ xy
  obtain ⟨t,tw,rfl⟩ := image _ yy
  obtain ⟨rd,hr⟩ := cls _ rw
  obtain ⟨td,ht⟩ := cls _ tw
  have ce := sharp_actual_em_internal_frame_codes G cut.2
  intro a e am em vary c cc
  refine sharp_actual_em_context_sections hm hr ht a e am em ?_ c (ce ▸ cc)
  intro h hw
  rcases vary _ hw with ⟨eq,ha|hb|⟨l,ld,hz⟩⟩|⟨ax,ey⟩
  · exact .inl ⟨eq,.inl ha⟩
  · exact .inl ⟨eq,.inr hb⟩
  · exact .inr ⟨l,(V.mem_succ _ _).mpr (.inl ld),((read _ rd).2.2 _ ld).trans hz.symm,
      ((read _ td).2.2 _ ld).trans (hz.symm.trans eq)⟩
  · exact .inr ⟨d,(V.mem_succ _ _).mpr (.inr rfl), (read _ rd).2.1.trans ax.symm,
      (read _ td).2.1.trans ey.symm⟩

end IU13B2.Dyadic.InternalTree.Loom
