import IU11122GroundSymbolThinning

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b μ S β g E H K Z C I C₀ f h D U E' : V.obj}
variable {k z J W A π Q B ρ N O d α e R Y G M L T P x i n l : V.obj}

/-- The countable indices and the part of C in the range of the
original symbol injection. The two restricted graphs are mutual inverses. -/
structure IndexRestriction (V : ZFCModel.{0}) (k z C I C₀ f h : V.obj) : Prop where
  indices : ∀ i, V.mem i I ↔ V.mem i k ∧ ∃ y, V.atPair z i y ∧ V.mem y C
  values : ∀ i, V.mem i I ↔ V.mem i k ∧ V.mem (V.app z i) C
  codes : ∀ y, V.mem y C₀ ↔ V.mem y C ∧ ∃ i, V.mem i k ∧ V.atPair z i y
  graph : ∀ i y, V.atPair f i y ↔ V.mem i I ∧ V.atPair z i y
  forward : V.Map f I C₀
  injective : V.InjOn f I
  onto : V.Onto f I C₀
  entry : ∀ i, V.mem i I → V.app f i = V.app z i
  backward : V.Map h C₀ I
  back_inj : V.InjOn h C₀
  back_onto : V.Onto h C₀ I
  left : ∀ i, V.mem i I → V.app h (V.app f i) = i
  right : ∀ y, V.mem y C₀ → V.app f (V.app h y) = y
  count : V.AtMost I V.omega
  code_count : V.AtMost C₀ V.omega

/-- Separate the two sets directly in k and C. Selection on the
restricted graph keeps the original index labels. -/
theorem restrict_symbol_indices (sym : Symbols V k S z) (small : V.AtMost C V.omega) :
    ∃ I C₀ f h, IndexRestriction V k z C I C₀ f h := by
  have mz := sym.2.1
  obtain ⟨I,hi⟩ := V.cut k (push z (V.env C)) (fun s =>
    ∃ y, V.atPair (s 1) (s 0) y ∧ V.mem y (s 2)) (by int16410)
  change ∀ i, V.mem i I ↔ V.mem i k ∧ ∃ y, V.atPair z i y ∧ V.mem y C at hi
  obtain ⟨C₀,hc⟩ := V.cut C (push k (V.env z)) (fun s =>
    ∃ i, V.mem i (s 1) ∧ V.atPair (s 2) i (s 0)) (by int16410)
  change ∀ y, V.mem y C₀ ↔ V.mem y C ∧ ∃ i, V.mem i k ∧ V.atPair z i y at hc
  have val (i) : V.mem i I ↔ V.mem i k ∧ V.mem (V.app z i) C := by
    refine (hi i).trans (and_congr_right fun mi => ?_)
    constructor
    · rintro ⟨_,iy,my⟩
      rw [map_at mz iy]
      exact my
    exact fun my => ⟨_,(mz.2 _ mi).2,my⟩
  obtain ⟨r,rel⟩ := V.relate I C₀ (V.env z)
    (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
  change V.Rel I C₀ r (V.atPair z) at rel
  obtain ⟨f,mf,row⟩ := select rel (by
    intro i mi
    obtain ⟨mk,y,iy,my⟩ := (hi i).mp mi
    exact ⟨y,(hc y).mpr ⟨my,i,mk,iy⟩,iy⟩)
  have eq (i) (mi : V.mem i I) : V.app f i = V.app z i := (map_at mz (row i mi)).symm
  have graph (i y) : V.atPair f i y ↔ V.mem i I ∧ V.atPair z i y := by
    constructor
    · intro iy
      have mi := (pair_domain mf iy).1
      rw [← map_at mf iy]
      exact ⟨mi,row i mi⟩
    rintro ⟨mi,iy⟩
    rw [← map_at mz iy,← eq i mi]
    exact (mf.2 _ mi).2
  have inj : V.InjOn f I := by
    intro i j mi mj same
    rw [eq i mi,eq j mj] at same
    exact sym.2.2 i j ((hi i).mp mi).1 ((hi j).mp mj).1 same
  have onto : V.Onto f I C₀ := by
    intro y my
    obtain ⟨mem,i,mk,iy⟩ := (hc y).mp my
    have mi := (hi i).mpr ⟨mk,y,iy,mem⟩
    exact ⟨i,mi,(eq i mi).trans (map_at mz iy)⟩
  obtain ⟨h,mh,ih,oh,left⟩ := ZFCModel.inverse mf inj onto
  have count : V.AtMost C₀ V.omega :=
    ZFCModel.trans (sub_bound (fun y my => ((hc y).mp my).1)) small
  refine ⟨I,C₀,f,h,hi,val,hc,graph,mf,inj,onto,eq,mh,ih,oh,left,?_,
    ZFCModel.trans ⟨f,mf,inj⟩ count,count⟩
  intro y my
  obtain ⟨i,mi,rfl⟩ := onto _ my
  rw [left i mi]

theorem empty_index_restriction (res : IndexRestriction V k z C I C₀ f h)
    (empty : k = V.empty) : I = V.empty ∧ C₀ = V.empty := by
  subst k
  refine ⟨empty_bound (V := V) (fun i mi => ((res.indices i).mp mi).1),?_⟩
  apply empty_bound (V := V)
  intro y my
  obtain ⟨_,i,mi,_⟩ := (res.codes y).mp my
  exact (V.laws.empty_spec _ mi).elim

end
end IU11122
