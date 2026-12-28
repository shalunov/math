import IU11121RowsStageTable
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


variable {st : V.obj → Forcing.Stage V.toSets}
  {J₀ C₀ E₀ A₀ R₀ B₀ : V.obj}

variable (tab : StageTable V st J₀ C₀ E₀ A₀ R₀)
include tab
variable [Countable V.obj]

theorem segment_valid_iff :
    inSegment V J₀ C₀ E₀ A₀ B₀ V.omega p ↔ (smallSegment V st J₀ B₀).valid p := by
  constructor
  · rintro ⟨⟨s,hj,ho,mp⟩,cond⟩
    refine ⟨⟨⟨s,B₀,hj,ho,mp⟩,?_⟩,?_⟩
    · intro i hi
      obtain ⟨u,c,e,a,pr,hc,he,ha,m,t⟩ := cond i hi
      rw [(tab.conditions i hi c).mp hc] at m
      rw [(tab.edges i hi e).mp he,(tab.carrier i hi a).mp ha] at t
      have valid := ((tab.code i hi).valid _).mp m
      refine ⟨u,pr,valid,?_⟩
      rintro ⟨x,hx⟩
      have k := t x hx
      rw [Forcing.map_unique V.laws mp hx] at k
      exact (accepts_iff (tab.code i hi) valid).mp k
    · intro i a h
      obtain ⟨j,hj,e⟩ := mp.1 _ h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
      exact (mp.2 _ hj).1
  · rintro ⟨⟨⟨s,_,hj,ho,mp⟩,cond⟩,bd⟩
    refine ⟨⟨s,hj,ho,mp.1,fun i hi => ⟨bd i _ (mp.2 i hi).2,(mp.2 i hi).2⟩⟩,?_⟩
    intro i hi
    obtain ⟨u,pr,valid,ok⟩ := cond i hi
    refine ⟨u,_,_,_,pr,(tab.conditions i hi _).mpr rfl,(tab.edges i hi _).mpr rfl,
      (tab.carrier i hi _).mpr rfl,((tab.code i hi).valid _).mpr valid,?_⟩
    intro n hn
    rw [Forcing.map_unique V.laws mp hn]
    exact (accepts_iff (tab.code i hi) valid).mpr (ok ⟨n,hn⟩)

theorem segment_refinement_iff (hp : (smallSegment V st J₀ B₀).valid p)
    (hq : (smallSegment V st J₀ B₀).valid q) :
    extendsSegment V J₀ E₀ R₀ p q ↔ (smallSegment V st J₀ B₀).below p q := by
  obtain ⟨_,_,_,_,mp⟩ := hp.1.1
  obtain ⟨_,_,_,_,mq⟩ := hq.1.1
  constructor
  · rintro ⟨dom,cond⟩
    refine ⟨dom,?_⟩
    intro i hi u v hp' hq'
    obtain ⟨e,r,he,hr,edge,t⟩ := cond i hi u v hp' hq'
    rw [(tab.edges i hi e).mp he] at edge t
    rw [(tab.relation i hi r).mp hr] at t
    have ref := ((tab.code i hi).edge _ _).mp edge
    refine ⟨ref,fun h => ?_⟩
    obtain ⟨a,ha⟩ := dom i h
    obtain ⟨b,hb⟩ := h
    have k := t a b ha hb
    rw [Forcing.map_unique V.laws mp ha,Forcing.map_unique V.laws mq hb] at k
    exact (below_iff (tab.code i hi) ref.1).mp k
  · rintro ⟨dom,cond⟩
    refine ⟨dom,?_⟩
    intro i hi u v hp' hq'
    obtain ⟨ref,ext⟩ := cond i hi u v hp' hq'
    refine ⟨_,_,(tab.edges i hi _).mpr rfl,(tab.relation i hi _).mpr rfl,
      ((tab.code i hi).edge _ _).mpr ref,?_⟩
    intro a b ha hb
    rw [Forcing.map_unique V.laws mp ha,Forcing.map_unique V.laws mq hb]
    exact (below_iff (tab.code i hi) ref.1).mpr (ext ⟨b,hb⟩)

end
end IU11121.Spectra.FreshRows
