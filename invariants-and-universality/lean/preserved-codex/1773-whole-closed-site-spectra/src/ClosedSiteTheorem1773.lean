import SpectrumProducer1773

/-! §17.7.3 (uni:val:spectrum). The graph, section, and all of the ladders belong to the specified ground. The selection and the generic are used unchanged in every clause. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace ClosedSites.Model.Preparation
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Shared
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open scoped Classical
variable {M N D L V T E J X Y I A R H U K a b c i p r S : ZFSet.{u}} {δ : Ordinal.{u}}
variable {Q : InternalForcing M} {G : Set Q.Conditions}
variable {P : Input M D → InternalForcing M}

open Fusion.Collect Fusion.Indices

structure Construction (Z : GroundZF M) (h : Hyp M D L) (a b : ZFSet.{u})
    (d : Data M D L V T E J X Y) (I A R H U K : ZFSet.{u})
    (P : Input M D → InternalForcing M) : Prop where
  ground : GroundData M D L V a b T E J X Y I A R H U K
  products : SameProducts d P
  extensions : ∀ s, OnProduct Z h d s (P s)
  codes : CommonSpectrum Z D L V a b T E I A R H K P
  selections : AllSelections Z D L V T R H K P
  unions : Unions M D L V T
  minima : ∀ s, ∀ G : Set (P s).Conditions, Generic (P s) G →
    CutMinima (extension (P s) G) D L V T s.val
  actual : Countable ↥M → Realizations Z D L V R P

/-- Uniform in the choice of a legal scale meeting the additional width condition. -/
theorem uni_val_spectrum_on (Z : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M)
    (h : Hyp M D L) (z : CollectionZF M) (ac : Indexing M)
    (ix : IndexData M L a b) (hv : V ∈ M) (scale : Scale M D L V) (w : Wide b L V) :
    ∃ T E J X Y I A R H U K, ∃ d : Data M D L V T E J X Y,
      ∃ P : Input M D → InternalForcing M, Construction Z h a b d I A R H U K P := by
  obtain ⟨T,E,J,X,Y,d,P,same,run⟩ := Producer1772 Z down h z ac hv scale
  obtain ⟨I,A,R,H,U,K,t⟩ := ground_for_row h ix w d
  have v := ground_to_common (P := P) Z h t (by
    intro s G gen
    have u := (run s).2 G gen
    exact ⟨u.1,u.2.1⟩)
  refine ⟨T,E,J,X,Y,I,A,R,H,U,K,d,P,t,same,run,v,v.all t h,t.unions h,
    fun s G gen => ((v.2.2.1 s G gen).1).minima h.cf.1 (t.unions h),?_⟩
  intro count
  exact v.realizations h.cf.1 same.nonempty (fun s => ((run s).1 count).2.2)

/-- The printed closed sets, first as the exact range of the ground graph
and then as the exact range of the valency spectra on every family of
actual generics. No scale, map, table, model display or filter is assumed. -/
theorem uni_val_spectrum (Z : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M)
    (h : Hyp M D L) (z : CollectionZF M) (ac : Indexing M) (nf : ¬ Fixed M L) :
    ∃ a b V, IndexData M L a b ∧ V ∈ M ∧ Scale M D L V ∧ Wide b L V ∧ cut L V D = L ∧
    (∀ p ∈ through D, Limit p → CutData M D L V a b p (cut L V p)) ∧
    ∃ T E J X Y I A R H U K, ∃ d : Data M D L V T E J X Y,
    ∃ P : Input M D → InternalForcing M,
      Construction Z h a b d I A R H U K P ∧
      (∀ C : Set (Set.Iic D.rank),
        (∃ s : Input M D, pair s.val (closedSet C) ∈ R) ↔
          closedSet C ∈ M ∧ IsClosed C ∧ ∀ i ∈ C,
            ¬ AccPt i (Filter.principal C) → Cof M (ord i.val) (ord Ordinal.omega0)) ∧
      ∀ g : ∀ s, Set (P s).Conditions, (∀ s, Generic (P s) (g s)) →
        ∀ C : Set (Set.Iic D.rank),
          (∃ s, spectrum (extension (P s) (g s)) L V D.rank = C) ↔
            closedSet C ∈ M ∧ IsClosed C ∧ ∀ i ∈ C,
              ¬ AccPt i (Filter.principal C) → Cof M (ord i.val) (ord Ordinal.omega0) := by
  obtain ⟨a,b,V,ix,hv,scale,w⟩ := choose_sites (spaceFrom Z down h.index) h nf
  obtain ⟨T,E,J,X,Y,I,A,R,H,U,K,d,P,v⟩ := uni_val_spectrum_on Z down h z ac ix hv scale w
  exact ⟨a,b,V,ix,hv,scale,w,v.ground.endpoint,v.ground.bounds,T,E,J,X,Y,I,A,R,H,U,K,d,P,v,
    fun C => (v.codes.1 _).trans (rank_points h.cf.1 C),v.selections.2.2⟩

/-- For an externally countable supplied ground choose all actual generics
simultaneously. The same range is obtained if the filters also vary. -/
theorem uni_val_spectrum_extension (Z : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M)
    (h : Hyp M D L) (z : CollectionZF M) (ac : Indexing M) (nf : ¬ Fixed M L)
    [Countable ↥M] :
    ∃ a b V, IndexData M L a b ∧ V ∈ M ∧ Scale M D L V ∧ Wide b L V ∧
    ∃ T E J X Y I A R H U K, ∃ d : Data M D L V T E J X Y,
    ∃ P : Input M D → InternalForcing M, Construction Z h a b d I A R H U K P ∧
      DenseRange Z D L V R P ∧
      (∃ g : ∀ s, Set (P s).Conditions, (∀ s, Generic (P s) (g s)) ∧
        ∀ C : Set (Set.Iic D.rank),
          (∃ s, spectrum (extension (P s) (g s)) L V D.rank = C) ↔
            closedSet C ∈ M ∧ IsClosed C ∧ ∀ i ∈ C,
              ¬ AccPt i (Filter.principal C) → Cof M (ord i.val) (ord Ordinal.omega0)) ∧
      ∀ C : Set (Set.Iic D.rank),
        (∃ s, ∃ G : Set (P s).Conditions, Generic (P s) G ∧
            spectrum (extension (P s) G) L V D.rank = C) ↔
          closedSet C ∈ M ∧ IsClosed C ∧ ∀ i ∈ C,
            ¬ AccPt i (Filter.principal C) → Cof M (ord i.val) (ord Ordinal.omega0) := by
  obtain ⟨a,b,V,ix,hv,sc,w,_,_,T,E,J,X,Y,I,A,R,H,U,K,d,P,v,_⟩ :=
    uni_val_spectrum Z down h z ac nf
  obtain ⟨dense,_,simultaneous,full⟩ := v.actual inferInstance
  exact ⟨a,b,V,ix,hv,sc,w,T,E,J,X,Y,I,A,R,H,U,K,d,P,v,dense,simultaneous,full⟩

end ClosedSites.Model.Preparation
end
