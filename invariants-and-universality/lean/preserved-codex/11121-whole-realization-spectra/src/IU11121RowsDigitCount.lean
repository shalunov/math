import IU11121RowsFullProjection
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

theorem positive_width (sc : Scale V.toSets Φ N) (bk : DigitBook V N d C)
    (mi : V.mem i V.omega) : V.mem V.empty (V.app d i) := by
  obtain ⟨X,sx,mc,inj,onto⟩ := bk.2.2 _ mi
  obtain ⟨e,n,pe,_,_,pw⟩ := (sc.2.2 _ mi).2.2.2
  let a : Iℕ V := ⟨e,pe.2.1⟩
  let l : Iℕ V := ⟨V.app d i,(bk.1.2 _ mi).1⟩
  have p : powerNat V.toSets V.two l.val (V.app N i) :=
    ⟨pw.1,l.property,pw.2.2.1,X,sx,_,mc,inj,onto⟩
  have eq : internalExp 2 l = internalExp 2 (a+1) := by
    apply ProductSpace.N.ext
    rw [← binary_power.mp p,← binary_power.mp (show powerNat V.toSets V.two
      (a+1).val (V.app N i) by rw [next_val]; exact pw)]
  suffices 0 < l from ProductSpace.N.lt.mp this
  by_contra! le
  rw [le_antisymm le (ProductSpace.N.nonneg _)] at eq
  exact ((binary_mono (ProductSpace.N.nonneg _)).trans_lt (exp_binary_rise a)).ne eq

theorem digit_count (sc : Scale V.toSets Φ N) (bk : DigitBook V N d C)
    (db : BitDomain V d V.omega J) : V.Equinum V.omega J := by
  obtain ⟨S,sq⟩ := V.cartesian V.omega V.omega
  refine antisymm ?_ (ZFCModel.trans (sub_bound ?_) (V.omega_square sq))
  · obtain ⟨R,rd⟩ := V.relate V.omega J (V.env V.empty)
      (fun z => z 1 = V.ordered (z 0) (z 2)) (by sets16410)
    obtain ⟨f,mf,ev⟩ := select rd (by
      intro i mi
      exact ⟨_,(db _).mpr ⟨i,V.empty,mi,positive_width sc bk mi,rfl⟩,rfl⟩)
    refine ⟨_,mf,?_⟩
    intro i j mi mj eq
    exact (ordered_inj (M:=V) ((ev _ mi).symm.trans (eq.trans (ev _ mj)))).1
  intro z mz
  obtain ⟨i,j,mi,mj,rfl⟩ := (db _).mp mz
  exact (sq _).mpr ⟨i,j,mi,V.omega_ord.1 _ (bk.1.2 _ mi).1 _ mj,rfl⟩

theorem BaseChange.injOn (h : BaseChange V W ι) (mf : V.Map f a b) (inj : V.InjOn f a) :
    W.InjOn (ι f) (ι a) := by
  intro u v mu mv e
  obtain ⟨x,mx,rfl⟩ := (h.members _ _).mp mu
  obtain ⟨y,my,rfl⟩ := (h.members _ _).mp mv
  rw [h.app mf mx,h.app mf my] at e
  exact congrArg ι (inj _ _ mx my (h.inject e))

theorem BaseChange.bits (h : BaseChange V W ι) (mu : V.Map u J V.two) :
    W.Map (ι u) (ι J) W.two := by rw [← h.two];exact h.map mu

theorem BaseChange.view (bc : BaseChange V W ι) {X' Z' p' : W.obj}
    (sx : Space V J X) (sz : Space V L Z) (L₀ : Lens V L Z J X h p)
    (sx' : Space W (ι J) X') (sz' : Space W (ι L) Z')
    (L₁ : Lens W (ι L) Z' (ι J) X' (ι h) p') (mw : V.mem w Z) :
    W.app p' (ι w) = ι (V.app p w) := by
  have wm := (sz _).mp mw
  have um := (sx _).mp (L₀.mp.2 _ mw).1
  have w' := (sz' _).mpr (bc.bits wm)
  apply W.map_ext ((sx' _).mp (L₁.mp.2 _ w').1) (bc.bits um)
  intro z mz
  obtain ⟨j,mj,rfl⟩ := (bc.members _ _).mp mz
  rw [L₁.view _ w' _ ((bc.mem _ _).mpr mj),bc.app L₀.mh mj,
    bc.app wm (L₀.mh.2 _ mj).1,bc.app um mj,L₀.view _ mw _ mj]

end
end IU11121.Spectra.FreshRows
