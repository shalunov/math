import IU11121RowsNamedStage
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

theorem prefix_exists (V : ZFCModel.{0}) (f i : V.obj) :
    ∃ r, Forcing.Prefix V.toSets f i r := by
  obtain ⟨r,hr⟩ := V.cut f (V.env i)
    (fun z => ∃ j v, V.mem j (z 1) ∧ z 0 = V.ordered j v) (by sets16410)
  exact ⟨r,hr⟩

theorem prefix_at (pre : Forcing.Prefix V.toSets f i r) :
    V.atPair r j a ↔ V.atPair f j a ∧ V.mem j i := by
  refine (pre _).trans ⟨?_,fun h => ⟨h.1,j,a,h.2,rfl⟩⟩
  rintro ⟨at',x,y,m,k⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) k
  exact ⟨at',m⟩

theorem prefix_map (pre : Forcing.Prefix V.toSets f i r) (mf : V.Map f J X)
    (sub : V.sub i J) : V.Map r i X ∧ ∀ j, V.mem j i → V.app r j = V.app f j := by
  obtain ⟨g,mg,read⟩ := restrict_map mf sub
  have h : Forcing.Prefix V.toSets f i g := by
    intro t
    constructor
    · intro mt
      obtain ⟨j,mj,rfl⟩ := mg.1 t mt
      rw [read _ mj]
      exact ⟨(mf.2 _ (sub _ mj)).2,_,_,mj,rfl⟩
    rintro ⟨mt,j,y,mj,rfl⟩
    change V.atPair g j y
    rw [← map_at mf (show V.atPair f j y from mt),← read j mj]
    exact (mg.2 _ mj).2
  rw [unique_prefix V.laws pre h]
  exact ⟨mg,read⟩

theorem prefix_cut (pre : Forcing.Prefix V.toSets f i r) (cut : Forcing.Prefix V.toSets r j s)
    (sub : V.sub j i) : Forcing.Prefix V.toSets f j s := by
  intro t
  rw [cut,pre]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun ⟨m,x,y,k,e⟩ => ⟨⟨m,x,y,sub _ k,e⟩,x,y,k,e⟩⟩

theorem prefix_agree (mf : V.Map f J X) (mg : V.Map g I Y)
    (sub : V.sub i J) (sub' : V.sub i I) (pr : Forcing.Prefix V.toSets f i r)
    (ps : Forcing.Prefix V.toSets g i s)
    (eq : ∀ j, V.mem j i → V.app f j = V.app g j) : r = s := by
  obtain ⟨mr,er⟩ := prefix_map pr mf sub
  obtain ⟨ms,es⟩ := prefix_map ps mg sub'
  apply V.laws.ext
  intro t
  constructor
  · intro m
    obtain ⟨j,mj,rfl⟩ := mr.1 _ m
    rw [er _ mj,eq _ mj,← es _ mj]
    exact (ms.2 _ mj).2
  intro m
  obtain ⟨j,mj,rfl⟩ := ms.1 _ m
  rw [es _ mj,← eq _ mj,← er _ mj]
  exact (mr.2 _ mj).2

abbrev GroundStep (V : ZFCModel.{0}) :=
  (ℕ → V.obj) → V.obj → V.obj → V.obj → Prop

def StepCode (V : ZFCModel.{0}) (L : GroundStep V) :=
  ∀ (ι : ℕ → ℕ) (i f a : ℕ), V.D (fun z => L (fun n => z (ι n)) (z i) (z f) (z a))

def History (V : ZFCModel.{0}) (L : GroundStep V) (e : ℕ → V.obj) (J f : V.obj) :=
  (∃ r, V.Map f J r) ∧ ∀ i, V.mem i J →
    ∃ h y, Forcing.Prefix V.toSets f i h ∧ V.atPair f i y ∧ L e i h y

variable {L₀ : GroundStep V} {σ : ℕ → V.obj}

theorem prefixD (V : ZFCModel.{0}) (f i h : ℕ) :
    V.D (fun z => Forcing.Prefix V.toSets (z f) (z i) (z h)) := by
  unfold Forcing.Prefix
  sets16410

theorem historyD (d : StepCode V L₀) (ι : ℕ → ℕ) (j f : ℕ) :
    V.D (fun z => History V L₀ (fun n => z (ι n)) (z j) (z f)) :=
  (D.some (D.graph V (f+1) (j+1) 0)).both (D.every ((D.atom V 0 (j+1)).imp
    (D.some (D.some ((prefixD V (f+3) 2 1).both
      ((D.atPair V (f+3) 2 0).both (d (fun n => ι n+3) 2 1 0)))))))

theorem History.step (hist : History V L₀ σ J f) (mi : V.mem i J)
    (pre : Forcing.Prefix V.toSets f i h) : L₀ σ i h (V.app f i) := by
  obtain ⟨_,mf⟩ := hist.1
  obtain ⟨r,y,hr,e,k⟩ := hist.2 i mi
  rw [unique_prefix V.laws pre hr,map_at mf e]
  exact k

end
end IU11121.Spectra.FreshRows
