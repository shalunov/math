import IU11121RowsProjectFailure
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

def FirstRun (V : ZFCModel.{0}) (J f p T y F : V.obj) :=
  ∃ n x, V.mem n V.omega ∧ V.Map x J V.two ∧ RowView V J (V.app f n) y x ∧
    MatchesTape V p T F x ∧ RunsForever V p T x ∧
      ∀ i u, V.mem i n → V.Map u J V.two → RowView V J (V.app f i) y u → ¬RunsForever V p T u

theorem first_run (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tr : InternalTree.Tree V.toSets κ Φ N p T r) (nn : Norms V.toSets T p)
    (mass : InternalTree.Positive V.toSets κ N p T r)
    (sq : V.Product V.omega V.omega J) (law : Data V L Z b c g μ)
    (mf : V.Map f V.omega B) (ft : FreshTrials V J L f) (pos : IU11121.Positive V.toSets b μ S) :
    ∃ q, InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q p ∧
      ∀ {G₀ : Set V.obj}, Generic (InternalTree.order V.toSets κ Φ N) G₀ → q ∈ G₀ →
      ∀ {W : ZFCModel.{0}} {ι : V.obj → W.obj}, StandardApp W → BaseChange V W ι → ∀ F Z₁,
      GenericMatrix V G₀ W ι F → Space W (ι L) Z₁ →
      ∃ y, W.mem y Z₁ ∧ Adherent W (ι L) (ι S) y ∧ FirstRun W (ι J) (ι f) (ι p) (ι T) y F := by
  obtain ⟨X,b',c',g',ν,Q⟩ := Data.for_bits V J
  obtain ⟨m,pm,sus⟩ := positive_mass tr.2.1 mass 1
  rw [one_mul] at sus
  obtain ⟨z,wz⟩ := low_set 1 m
  obtain ⟨A,ma,le,_,read⟩ := tape_law std sc tr sq Q pm wz sus
  have pa : IU11121.Positive V.toSets b' ν A :=
    ⟨ma,fun e => weight_pos ProductSpace.N.one_pos pm wz (empty_bound (by rwa [e] at le))⟩
  obtain ⟨n,C,mn,pc,cl,cs,good,bad⟩ := first_trial std law Q pos pa ft
  obtain ⟨u,ln⟩ := lens_of Q.alg.1 law.alg.1 (ft.1 _ mn).1 (ft.1 _ mn).2
  obtain ⟨D,pd,_,im⟩ := positive_lens_image std law Q ln (V.omega_square sq) cl pc
  have live (x) (mx : V.mem x D) : LiveTape V κ N p T x := by
    obtain ⟨m,w,mw,rfl⟩ := (im _).mp mx
    obtain ⟨y,my,v⟩ := good w mw
    have e := V.map_ext ((Q.alg.1 _).mp m) ((Q.alg.1 _).mp (Q.sub pa.1 _ my))
      (fun i mi => (ln.view _ (law.sub pc.1 _ mw) _ mi).trans (v _ mi))
    rw [e]
    exact ((read _).mp my).2
  obtain ⟨q,cq,ref,force⟩ := generic_thinning std sc tr nn sq Q pd live
  refine ⟨q,cq,ref,?_⟩
  intro G₀ gen mq W ι std' bc F Z₁ mat sp
  obtain ⟨X',sx⟩ := W.map_space (ι J) W.two
  obtain ⟨x,mx,near,hit⟩ := force gen mq bc F X' mat sx
  obtain ⟨y,my,adh,v⟩ := im.read_new std' bc (law.sub pc.1) law.alg.1 sp Q.alg.1 ln (V.omega_square sq) near
  have mp := gen.weaker _ mq p ⟨cq,⟨T,r,tr,nn,mass⟩,ref⟩
  refine ⟨y,my,?_,ι n,x,(bc.nat _).mpr mn,(sx _).mp mx,?_,hit,
    Matched.run sc tr gen bc mat mp hit,?_⟩
  · intro K fin
    obtain ⟨a,ma,eq⟩ := adh _ fin
    exact ⟨a,(bc.sub _ _).mpr cs _ ma,eq⟩
  · rw [bc.app mf mn]
    exact v
  intro a t ma mt e
  obtain ⟨i,mi,rfl⟩ := (bc.members _ _).mp ma
  have k := V.omega_ord.1 _ mn _ mi
  rw [bc.app mf k] at e
  exact miss_new std bc sc tr sq law Q (ft.1 _ k).1 (ft.1 _ k).2 pc cl
    (fun _ _ mw mx l => bad _ _ _ mi mw ((read _).mpr ⟨mx,l⟩)) adh mt e

end
end IU11121.Spectra.FreshRows
