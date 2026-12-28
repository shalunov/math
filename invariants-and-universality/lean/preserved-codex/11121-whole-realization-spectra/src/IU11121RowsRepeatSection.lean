import IU11121RowsFirstRun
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

theorem FirstRun.congr (hit : FirstRun V J f p T y F)
    (eq : ∀ n i, V.mem n V.omega → V.mem i J →
      V.app z (V.app (V.app f n) i) = V.app y (V.app (V.app f n) i)) :
    FirstRun V J f p T z F := by
  obtain ⟨n,x,mn,mx,v,mat,rn,miss⟩ := hit
  exact ⟨n,x,mn,mx,fun _ m => (eq _ _ mn m).trans (v _ m),mat,rn,
    fun i u mi mu view => miss _ _ mi mu fun j mj =>
      (eq _ _ (V.omega_ord.1 _ mn _ mi) mj).symm.trans (view _ mj)⟩

theorem repeat_section (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tr : InternalTree.Tree V.toSets κ Φ N p T r) (nn : Norms V.toSets T p)
    (mass : InternalTree.Positive V.toSets κ N p T r)
    (sq : V.Product V.omega V.omega J) (law : Data V L Z b c g μ)
    (mf : V.Map f V.omega B) (ft : FreshTrials V J L f) (hl : V.sub H L)
    (apart : ∀ n i, V.mem n V.omega → V.mem i J → ¬ V.mem (V.app (V.app f n) i) H)
    (cl : ProductClosed V Z c S) (bd : SectionsBounded V L Z c μ H S)
    (mw : V.mem w S) :
    ∃ q, InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q p ∧
      ∀ {G₀ : Set V.obj}, Generic (InternalTree.order V.toSets κ Φ N) G₀ → q ∈ G₀ →
      ∀ {W : ZFCModel.{0}} {ι : V.obj → W.obj}, StandardApp W → BaseChange V W ι → ∀ F Z₁,
      GenericMatrix V G₀ W ι F → Space W (ι L) Z₁ →
      ∃ z, W.mem z Z₁ ∧ Adherent W (ι L) (ι S) z ∧ SameBits W (ι H) z (ι w) ∧
        FirstRun W (ι J) (ι f) (ι p) (ι T) z F := by
  obtain ⟨D,pos,_,fr⟩ := bd.positive std law cl mw
  obtain ⟨q,cq,ref,force⟩ := first_run std sc tr nn mass sq law mf ft pos
  refine ⟨q,cq,ref,?_⟩
  intro G₀ gen mq W ι std' bc F Z₁ mat sp
  obtain ⟨y,my,near,hit⟩ := force gen mq std' bc F Z₁ mat sp
  have sz : V.sub S Z := fun _ m => ((cl.adhesion law _).mp m).1
  obtain ⟨z,mz,cz⟩ := clamp sp (bc.bit_space law.alg.1 sp sz _ ((bc.mem _ _).mpr mw)) my (ι H)
  refine ⟨z,mz,fr.lift bc law.alg.1 sz (sz _ mw) near cz,
    fun i mi => (cz _ ((bc.sub _ _).mpr hl _ mi)).1 mi,hit.congr ?_⟩
  intro n i mn mi
  obtain ⟨j,mj,rfl⟩ := bc.naturals mn
  obtain ⟨k,mk,rfl⟩ := (bc.members _ _).mp mi
  rw [bc.app mf mj,bc.app (ft.1 _ mj).1 mk]
  exact (cz _ ((bc.mem _ _).mpr ((ft.1 _ mj).1.2 _ mk).1)).2
    fun m => apart _ _ mj mk ((bc.mem _ _).mp m)

end
end IU11121.Spectra.FreshRows
