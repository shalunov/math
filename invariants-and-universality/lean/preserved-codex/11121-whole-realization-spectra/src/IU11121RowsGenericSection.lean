import IU11121RowsFrozenLift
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

theorem generic_section (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) (nn : Norms V.toSets T p)
    (sq : V.Product V.omega V.omega J) (law : Data V L Z b c g μ)
    (mh : V.Map h J L) (inj : V.InjOn h J) (hl : V.sub H L)
    (apart : ∀ i, V.mem i J → ¬ V.mem (V.app h i) H)
    (cl : ProductClosed V Z c S) (bd : SectionsBounded V L Z c μ H S)
    (mw : V.mem w S)
    (live : ∀ z x, V.mem z S → SameBits V H z w → V.Map x J V.two →
      RowView V J h z x → LiveTape V κ N p T x) :
    ∃ q, InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q p ∧
      ∀ {G₀ : Set V.obj}, Generic (InternalTree.order V.toSets κ Φ N) G₀ → q ∈ G₀ →
      ∀ {W : ZFCModel.{0}} {ι : V.obj → W.obj}, StandardApp W → BaseChange V W ι → ∀ F Z₁,
      GenericMatrix V G₀ W ι F → Space W (ι L) Z₁ →
      ∃ y x, W.mem y Z₁ ∧ Adherent W (ι L) (ι S) y ∧ SameBits W (ι H) y (ι w) ∧
        W.Map x (ι J) W.two ∧ RowView W (ι J) (ι h) y x ∧ MatchesTape W (ι p) (ι T) F x := by
  obtain ⟨X,b',c',g',ν,Q⟩ := Data.for_bits V J
  obtain ⟨v,ln⟩ := lens_of Q.alg.1 law.alg.1 mh inj
  obtain ⟨D,pos,cd,fr⟩ := bd.positive std law cl mw
  have cnt := V.omega_square sq
  obtain ⟨A,pa,_,im⟩ := positive_lens_image std law Q ln cnt cd pos
  have sz : V.sub S Z := by
    obtain ⟨_,_,df⟩ := cl
    exact fun _ m => ((df _).mp m).1
  have every (x) (mx : V.mem x A) : LiveTape V κ N p T x := by
    obtain ⟨xm,t,mt,rfl⟩ := (im _).mp mx
    obtain ⟨tz,z,mz,cz⟩ := (fr _).mp mt
    refine live z _ mz (fun _ m => (cz _ (hl _ m)).1 m) ((Q.alg.1 _).mp xm) ?_
    intro i mi
    exact ((cz _ (mh.2 _ mi).1).2 (apart i mi)).trans (ln.view _ tz i mi).symm
  obtain ⟨q,cq,ref,force⟩ := generic_thinning std sc tree nn sq Q pa every
  refine ⟨q,cq,ref,?_⟩
  intro G₀ gen mq W ι std' bc F Z₁ mat sp
  obtain ⟨X',sx⟩ := W.map_space (ι J) W.two
  obtain ⟨x,mx,near,hit⟩ := force gen mq bc F X' mat sx
  obtain ⟨y,my,adh,agree,view⟩ := fr.read_new im std' bc law.alg.1 sp Q.alg.1 ln cnt sz (sz _ mw) hl apart near
  exact ⟨y,x,my,adh,agree,(sx _).mp mx,view,hit⟩

end
end IU11121.Spectra.FreshRows
