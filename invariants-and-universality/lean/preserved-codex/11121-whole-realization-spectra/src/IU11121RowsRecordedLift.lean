import IU11121RowsRunAbsolute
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
variable {R : V.obj} {side : Bool}

open IU11121 (PosRat RatLT)
variable {z₀ z₁ l₀ r₀ l₁ r₁ l₂ r₂ : V.obj}

variable {d₀ d₁ w₀ w₁ U₀ U₁ : V.obj}

variable {b' c' g' : V.obj}

open IU16410.CohenRealization
variable {ι : V.obj → W.obj} {G₀ : Set V.obj}
variable {F₁ Z₁ w₁' J₁ : W.obj}

theorem RowView.lift (v : RowView V J h z x) (bc : BaseChange V W ι)
    (mh : V.Map h J L) (mz : V.Map z L V.two) (mx : V.Map x J V.two) :
    RowView W (ι J) (ι h) (ι z) (ι x) := by
  intro i mi
  obtain ⟨j,mj,rfl⟩ := (bc.members _ _).mp mi
  rw [bc.app mh mj,bc.app mz (mh.2 _ mj).1,bc.app mx mj,v _ mj]

theorem Recorded.lift (hit : Recorded V J f p z F) (bc : BaseChange V W ι)
    (row : TrialRow V J L H f) (mz : V.Map z L V.two) :
    Recorded W (ι J) (ι f) (ι p) (ι z) (ι F) := by
  obtain ⟨T,a,mp,n,x,mn,mx,v,t,rn,bad⟩ := hit
  obtain ⟨_,mf⟩ := row.mapped
  refine ⟨_,_,bc.map mp,_,_,(bc.nat _).mpr mn,bc.two ▸ bc.map mx,?_,
    (bc.tape mp).mpr t,(bc.run mp).mpr rn,?_⟩
  · rw [bc.app mf mn]
    exact v.lift bc (row.trials.1 _ mn).1 mz mx
  intro i u mi mu view r
  obtain ⟨j,mj,rfl⟩ := (bc.members _ _).mp mi
  have k := V.omega_ord.1 _ mn _ mj
  rw [bc.app mf k] at view
  obtain ⟨Z,sp⟩ := V.map_space L V.two
  obtain ⟨X,sx⟩ := V.map_space J V.two
  obtain ⟨h,inj⟩ := row.trials.1 _ k
  obtain ⟨t,ln⟩ := lens_of sx sp h inj
  have m := (sp _).mpr mz
  have mt := (sx _).mp (ln.mp.2 _ m).1
  have eq : RowView V J (V.app f j) z (V.app t z) := fun i mi => (ln.view _ m i mi).symm
  have e : u = ι (V.app t z) := W.map_ext mu (bc.two ▸ bc.map mt) fun i mi =>
    (view _ mi).symm.trans (eq.lift bc h mz mt i mi)
  subst u
  exact bad j _ mj mt eq ((bc.run mp).mp r)

theorem Valued.lift (h : Valued V G x y) (bc : BaseChange V W ι) :
    Valued W (ι G) (ι x) (ι y) := by
  obtain ⟨T,read,m⟩ := h
  refine ⟨ι T,?_,(bc.edge _ _ _).mpr m⟩
  intro u v e
  obtain ⟨a,b,ab,rfl,rfl⟩ := bc.entry e
  constructor
  · intro x p k mp
    obtain ⟨y,q,l,rfl,rfl⟩ := bc.entry k
    obtain ⟨w,mw,ew⟩ := (read _ _ ab).1 _ _ l ((bc.mem _ _).mp mp)
    exact ⟨_,(bc.mem _ _).mpr mw,(bc.edge _ _ _).mpr ew⟩
  intro w mw
  obtain ⟨z,mz,rfl⟩ := (bc.members _ _).mp mw
  obtain ⟨u,p,k,mp,r⟩ := (read _ _ ab).2 _ mz
  exact ⟨_,_,(bc.edge _ _ _).mpr k,(bc.mem _ _).mpr mp,(bc.edge _ _ _).mpr r⟩

theorem BaseChange.eval (bc : BaseChange V W ι) (G x) :
    ι (evaluate V G x) = evaluate W (ι G) (ι x) :=
  ((evaluated V G x).lift bc).unique (evaluated _ _ _)

end
end IU11121.Spectra.FreshRows
