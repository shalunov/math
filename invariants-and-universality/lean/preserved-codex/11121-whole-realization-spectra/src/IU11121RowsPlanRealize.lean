import IU11121RowsPlanRead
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

theorem RunPlan.realize (plan : RunPlan V J H f p T q w S)
    (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tr : InternalTree.Tree V.toSets κ Φ N p T r) (cp : InternalTree.Condition V.toSets κ Φ N p)
    (ref : InternalTree.Refines V.toSets q p)
    (sq : V.Product V.omega V.omega J) (sp : Space V L Z)
    (mf : V.Map f V.omega B) (ft : FreshTrials V J L f) (hl : V.sub H L)
    (sz : V.sub S Z) (mw : V.mem w S)
    (gen : Generic (InternalTree.order V.toSets κ Φ N) G₀) (mq : q ∈ G₀)
    (std' : StandardApp W) (bc : BaseChange V W ι)
    (mat : GenericMatrix V G₀ W ι F₁) (sp' : Space W (ι L) Z₁) :
    ∃ z, W.mem z Z₁ ∧ Adherent W (ι L) (ι S) z ∧ SameBits W (ι H) z (ι w) ∧
      FirstRun W (ι J) (ι f) (ι p) (ι T) z F₁ := by
  obtain ⟨n,C,mn,cs,same,hit,stop⟩ := plan
  have cz := join_sub (V:=V) cs sz
  obtain ⟨U,v,tq,_,_⟩ := gen.valid _ mq
  obtain ⟨X,sx⟩ := V.map_space J V.two
  obtain ⟨u,ln⟩ := lens_of sx sp (ft.1 _ mn).1 (ft.1 _ mn).2
  obtain ⟨B,im⟩ := lens_image std X u C
  obtain ⟨X',sx'⟩ := W.map_space (ι J) W.two
  have hits (s) (ms : V.mem s U) : ∃ x, V.mem x B ∧ MatchesTape V p T s x := by
    obtain ⟨_,m⟩ := tq.1
    obtain ⟨z,x,mz,mx,view,hx⟩ := hit _ _ (m.2 _ ms).2
    exact ⟨x,(im _).mpr ⟨(sx _).mpr mx,z,mz,V.map_ext
      ((sx _).mp (ln.mp.2 _ (cz _ mz)).1) mx fun i mi =>
        (ln.view _ (cz _ mz) _ mi).trans (view _ mi)⟩,hx⟩
  obtain ⟨x,mx,near,matx⟩ := plan_hits std sc tr sq sx (fun _ m => ((im _).mp m).1) tq hits gen mq bc mat sx'
  obtain ⟨y,my,adh,view⟩ := im.read_new std' bc cz sp sp' sx ln (V.omega_square sq) near
  have mp := gen.weaker _ mq p ⟨gen.valid _ mq,cp,ref⟩
  refine ⟨y,my,?_,SameBits.adhere bc sp cz (sz _ mw) hl same adh,
    ι n,x,(bc.nat _).mpr mn,(sx' _).mp mx,?_,matx,Matched.run sc tr gen bc mat mp matx,?_⟩
  · intro K fin
    obtain ⟨a,ma,eq⟩ := adh _ fin
    exact ⟨a,(bc.sub _ _).mpr cs _ ma,eq⟩
  · rw [bc.app mf mn]
    exact view
  intro a t ma mt e
  obtain ⟨i,mi,rfl⟩ := (bc.members _ _).mp ma
  have l := V.omega_ord.1 _ mn _ mi
  rw [bc.app mf l] at e
  obtain ⟨h,lh⟩ := lens_of sx sp (ft.1 _ l).1 (ft.1 _ l).2
  obtain ⟨A,ia⟩ := lens_image std X h C
  obtain ⟨k,mk,no⟩ := stop i mi
  refine stopped_new bc sc tr sq sx (fun _ m => ((ia _).mp m).1)
    ⟨k,mk,?_⟩ (ia.project_new bc cz sp sx lh adh e) mt
  intro b mb
  obtain ⟨m,z,mz,rfl⟩ := (ia _).mp mb
  exact no z _ mz ((sx _).mp m) fun _ m => (lh.view _ (cz _ mz) _ m).symm

end
end IU11121.Spectra.FreshRows
