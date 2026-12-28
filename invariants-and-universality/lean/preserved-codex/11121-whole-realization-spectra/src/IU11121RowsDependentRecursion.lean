import IU11121RowsHistorySelection
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}

open IU16410.CohenRealization
variable {L₀ : GroundStep V} {σ : ℕ → V.obj}


theorem verify_history (d : StepCode V L₀) (ord : V.Ordinal J) (mf : V.Map f J X)
    (step : ∀ i, V.mem i J → ∀ r, Forcing.Prefix V.toSets f i r →
      History V L₀ σ i r → L₀ σ i r (V.app f i)) : History V L₀ σ J f := by
  obtain ⟨B,hB⟩ := V.cut J (push f σ)
    (fun z => ¬ ∃ r y, Forcing.Prefix V.toSets (z 1) (z 0) r ∧ V.atPair (z 1) (z 0) y ∧
      L₀ (fun n => z (n+2)) (z 0) r y) (by
        apply D.neg
        apply D.some
        apply D.some
        exact (prefixD V 3 2 1).both ((D.atPair V 3 2 0).both (d (fun n => n+4) 2 1 0)))
  have bad (i) : V.mem i B ↔ V.mem i J ∧
      ¬ ∃ r y, Forcing.Prefix V.toSets f i r ∧ V.atPair f i y ∧ L₀ σ i r y := hB i
  refine ⟨⟨_,mf⟩,?_⟩
  intro j mj
  by_contra no
  obtain ⟨i,mi,min⟩ := V.laws.foundation B (nonempty_set ((bad _).mpr ⟨mj,no⟩))
  obtain ⟨mem,fail⟩ := (bad i).mp mi
  obtain ⟨r,pr⟩ := prefix_exists V f i
  apply fail
  refine ⟨r,_,pr,(mf.2 _ mem).2,step _ mem _ pr ?_⟩
  refine ⟨⟨_,(prefix_map pr mf (ord.1 _ mem)).1⟩,?_⟩
  intro k mk
  have ok := Classical.byContradiction fun h =>
    min _ mk ((bad _).mpr ⟨ord.1 _ mem _ mk,h⟩)
  obtain ⟨h,y,ph,at',val⟩ := ok
  obtain ⟨s,ps⟩ := prefix_exists V r k
  obtain rfl := unique_prefix V.laws ph (prefix_cut pr ps ((ord_mem ord mem).1 _ mk))
  exact ⟨_,_,ps,(prefix_at pr).mpr ⟨at',mk⟩,val⟩

/-- Internal transfinite dependent choice of noncanonical names or other objects.
Progress need only hold on earlier histories, and all recursion is on internal ordinals. -/
theorem dependent_history (d : StepCode V L₀) (ord : V.Ordinal J)
    (progress : ∀ i, V.mem i J → ∀ f, History V L₀ σ i f → ∃ y, L₀ σ i f y) :
    ∃ f, History V L₀ σ J f := by
  obtain ⟨h,U,⟨S,mh⟩,bound,boxes⟩ := rank_boxes d σ ord
  let ctx := push h σ
  obtain ⟨t,X,Y,mt,pick⟩ := history_selector (boundedStepD d) ctx ord U
  obtain ⟨f,hist⟩ := history_exists (lookupD V) (lookup_functional mt) ord
  obtain ⟨Z,mf⟩ := hist.1
  have strip {i g} (v : History V (BoundedStep V L₀) ctx i g) : History V L₀ σ i g := by
    refine ⟨v.1,?_⟩
    intro j mj
    obtain ⟨r,y,p,m,l,_⟩ := v.2 j mj
    exact ⟨r,y,p,m,l⟩
  refine ⟨f,strip (verify_history (boundedStepD d) ord mf ?_)⟩
  intro i mi r pr prior
  obtain ⟨W,mr⟩ := prior.1
  have inside (j) (mj : V.mem j i) : V.mem (V.app r j) (V.app h j) := by
    obtain ⟨k,pk⟩ := prefix_exists V r j
    obtain ⟨B,at',m⟩ := (prior.step mj pk).2
    rw [map_at mh (show V.atPair h j B from at')]
    exact m
  have room : V.Map r i U := ⟨mr.1,fun j mj => ⟨bound _ (ord.1 _ mi _ mj) _ (inside j mj),
    (mr.2 _ mj).2⟩⟩
  obtain ⟨y,my,k⟩ := boxes i mi r prior.1 inside (progress i mi r (strip prior))
  exact pick i mi r room ⟨y,k,_,(mh.2 _ mi).2,my⟩ _ (hist.step mi pr)

end
end IU11121.Spectra.FreshRows
