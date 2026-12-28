import IU11121RowsScaleTransfer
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

theorem BaseChange.book (h : BaseChange V W ι) (sc : Scale V.toSets Φ N) (bk : DigitBook V N d C) :
    DigitBook W (ι N) (ι d) (ι C) := by
  obtain ⟨md,⟨Z,mc⟩,rows⟩ := bk
  refine ⟨by rw [← h.omega];exact h.map md,⟨ι Z,by rw [← h.omega];exact h.map mc⟩,?_⟩
  intro j mj
  obtain ⟨i,mi,rfl⟩ := h.naturals mj
  rw [h.app md mi,h.app mc mi,h.app sc.2.1 mi]
  obtain ⟨F,sp,mf,inj,onto⟩ := rows _ mi
  refine ⟨ι F,?_,h.map mf,?_,?_⟩
  · intro x
    rw [← h.two]
    exact h.space (md.2 _ mi).1 sp x
  · intro u v mu mv eq
    obtain ⟨x,mx,rfl⟩ := (h.members _ _).mp mu
    obtain ⟨y,my,rfl⟩ := (h.members _ _).mp mv
    rw [h.app mf mx,h.app mf my] at eq
    exact congrArg ι (inj _ _ mx my (h.inject eq))
  intro v mv
  obtain ⟨x,mx,rfl⟩ := (h.members _ _).mp mv
  obtain ⟨y,my,eq⟩ := onto _ mx
  exact ⟨_,(h.mem _ _).mpr my,(h.app mf my).trans (congrArg ι eq)⟩

theorem BaseChange.domain (h : BaseChange V W ι) (md : V.Map d V.omega V.omega)
    (db : BitDomain V d V.omega J) : BitDomain W (ι d) W.omega (ι J) := by
  intro z
  rw [h.members]
  constructor
  · rintro ⟨v,mv,rfl⟩
    obtain ⟨i,j,mi,mj,rfl⟩ := (db _).mp mv
    exact ⟨ι i,ι j,(h.nat _).mpr mi,by rw [h.app md mi,h.mem];exact mj,h.ordered _ _⟩
  rintro ⟨i,j,mi,mj,rfl⟩
  obtain ⟨u,mu,rfl⟩ := h.naturals mi
  rw [h.app md mu] at mj
  obtain ⟨v,mv,rfl⟩ := (h.members _ _).mp mj
  exact ⟨_,(db _).mpr ⟨u,v,mu,mv,rfl⟩,h.ordered _ _⟩

theorem BaseChange.code (h : BaseChange V W ι) (bk : DigitBook V N d C)
    (db : BitDomain V d V.omega J)
    (dx : DigitWord V N V.omega x) (mw : V.Map w J V.two)
    (code : CodesDigits V d C V.omega x w) :
    CodesDigits W (ι d) (ι C) W.omega (ι x) (ι w) := by
  intro j mj
  obtain ⟨i,mi,rfl⟩ := h.naturals mj
  obtain ⟨F,mc⟩ := bk.2.1
  rw [h.app bk.1 mi,h.app mc mi,h.app dx.1 mi]
  obtain ⟨u,mu,cu,wu⟩ := code _ mi
  refine ⟨ι u,by rw [← h.two];exact h.map mu,(h.edge _ _ _).mpr cu,?_⟩
  intro z mz
  obtain ⟨a,ma,rfl⟩ := (h.members _ _).mp mz
  rw [← h.ordered,h.app mw ((db _).mpr ⟨i,a,mi,ma,rfl⟩),h.app mu ma,wu _ ma]

theorem BaseChange.full_word (h : BaseChange V W ι) (sc : Scale V.toSets Φ N)
    (dx : DigitWord V N V.omega x) : DigitWord W (ι N) W.omega (ι x) := by
  have l := h.word sc.2.1 (fun _ m => m) dx
  rw [h.omega] at l
  exact l

end
end IU11121.Spectra.FreshRows
