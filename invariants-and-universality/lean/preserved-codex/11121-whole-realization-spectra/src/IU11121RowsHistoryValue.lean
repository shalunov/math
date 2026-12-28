import IU11121RowsHistory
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


theorem History.shorten (hist : History V L₀ σ J f) (ord : V.Ordinal J)
    (mi : V.mem i J) (pre : Forcing.Prefix V.toSets f i h) : History V L₀ σ i h := by
  obtain ⟨_,mf⟩ := hist.1
  obtain ⟨mh,eq⟩ := prefix_map pre mf (ord.1 _ mi)
  refine ⟨⟨_,mh⟩,?_⟩
  intro j mj
  obtain ⟨r,pr⟩ := prefix_exists V h j
  refine ⟨r,_,pr,(mh.2 _ mj).2,?_⟩
  rw [eq _ mj]
  exact hist.step (ord.1 _ mi _ mj) (prefix_cut pre pr ((ord_mem ord mi).1 _ mj))

def FunctionalStep (V : ZFCModel.{0}) (L : GroundStep V) (e : ℕ → V.obj) :=
  ∀ i h, ∃! y, L e i h y

theorem history_unique (func : FunctionalStep V L₀ σ) (ord : V.Ordinal J)
    (hf : History V L₀ σ J f) (hg : History V L₀ σ J g) : f = g := by
  obtain ⟨_,mf⟩ := hf.1
  obtain ⟨_,mg⟩ := hg.1
  obtain ⟨D,hD⟩ := V.cut J (push f (V.env g))
    (fun z => ∃ x y, V.atPair (z 1) (z 0) x ∧ V.atPair (z 2) (z 0) y ∧ ¬ x = y) (by sets16410)
  have ds (i) : V.mem i D ↔ V.mem i J ∧ V.app f i ≠ V.app g i := by
    rw [hD]
    constructor
    · rintro ⟨m,x,y,u,v,h⟩
      refine ⟨m,?_⟩
      rw [map_at mf (show V.atPair f i x from u),map_at mg (show V.atPair g i y from v)]
      exact h
    exact fun ⟨m,h⟩ => ⟨m,_,_,(mf.2 _ m).2,(mg.2 _ m).2,h⟩
  have eq (i) (mi : V.mem i J) : V.app f i = V.app g i := by
    by_contra ne
    obtain ⟨k,mk,small⟩ := V.laws.foundation D (nonempty_set ((ds _).mpr ⟨mi,ne⟩))
    obtain ⟨m,neq⟩ := (ds _).mp mk
    obtain ⟨r,pr⟩ := prefix_exists V f k
    obtain ⟨s,ps⟩ := prefix_exists V g k
    have h := prefix_agree mf mg (ord.1 _ m) (ord.1 _ m) pr ps fun j mj =>
      Classical.byContradiction fun bad => small _ mj ((ds _).mpr ⟨ord.1 _ m _ mj,bad⟩)
    subst s
    exact neq ((func k r).unique (hf.step m pr) (hg.step m ps))
  apply V.laws.ext
  intro t
  constructor
  · intro m
    obtain ⟨i,mi,rfl⟩ := mf.1 _ m
    rw [eq i mi]
    exact (mg.2 _ mi).2
  intro m
  obtain ⟨i,mi,rfl⟩ := mg.1 _ m
  rw [← eq i mi]
  exact (mf.2 _ mi).2

def HistoryValue (V : ZFCModel.{0}) (L : GroundStep V) : GroundRelation V :=
  fun e i y => ∃ f, History V L e i f ∧ L e i f y

theorem historyValueD (d : StepCode V L₀) :
    InternallyCodedRelation V (HistoryValue V L₀) := fun ι j y =>
  D.some ((historyD d (fun i => ι i+1) (j+1) 0).both (d (fun i => ι i+1) (j+1) 0 (y+1)))

theorem value_unique (func : FunctionalStep V L₀ σ) (ord : V.Ordinal i)
    (hx : HistoryValue V L₀ σ i x) (hy : HistoryValue V L₀ σ i y) : x = y := by
  obtain ⟨f,hf,h⟩ := hx
  obtain ⟨g,hg,k⟩ := hy
  obtain rfl := history_unique func ord hf hg
  exact (func i f).unique h k

theorem assemble_history (d : StepCode V L₀) (func : FunctionalStep V L₀ σ)
    (ord : V.Ordinal J) (ok : ∀ i, V.mem i J → ∃ y, HistoryValue V L₀ σ i y) :
    ∃ f, History V L₀ σ J f := by
  obtain ⟨X,f,mf,ev⟩ := witness_function (historyValueD d) σ ok
  refine ⟨f,⟨_,mf⟩,?_⟩
  intro i mi
  obtain ⟨h,hh,k⟩ := ev i mi
  obtain ⟨Y,mh⟩ := hh.1
  have oi := ord_mem ord mi
  have eq (j) (mj : V.mem j i) : V.app f j = V.app h j := by
    obtain ⟨r,pr⟩ := prefix_exists V h j
    exact value_unique func (ord_mem oi mj) (ev _ (ord.1 _ mi _ mj))
      ⟨r,hh.shorten oi mj pr,hh.step mj pr⟩
  obtain ⟨r,pr⟩ := prefix_exists V f i
  have idh : Forcing.Prefix V.toSets h i h := by
    intro t
    refine ⟨fun m => ⟨m,?_⟩,And.left⟩
    obtain ⟨j,mj,e⟩ := mh.1 _ m
    exact ⟨j,_,mj,e⟩
  have same := prefix_agree mf mh (ord.1 _ mi) (fun _ m => m) pr idh eq
  exact ⟨r,_,pr,(mf.2 _ mi).2,same.symm ▸ k⟩

end
end IU11121.Spectra.FreshRows
