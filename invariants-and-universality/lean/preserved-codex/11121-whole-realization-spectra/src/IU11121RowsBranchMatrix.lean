import IU11121RowsLiveMass
import IU11121RowsGenericMatrix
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
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

def CofinalNodes (V W : ZFCModel.{0}) (ι : V.obj → W.obj) (U : V.obj) (F : W.obj) :=
  ∀ i, V.mem i V.omega → ∃ s, V.mem s U ∧ W.sub (ι s) F ∧ ∃ y, V.atPair s i y

theorem matrix_root (sc : Scale V.toSets Φ N)
    (g₀ : Generic (InternalTree.order V.toSets κ Φ N) G₀)
    (h : BaseChange V W ι) {F : W.obj} (mat : GenericMatrix V G₀ W ι F)
    (mq : q ∈ G₀) (tq : InternalTree.Tree V.toSets κ Φ N q U s) :
    W.sub (ι s) F := by
  obtain ⟨_,mf⟩ := mat.1
  obtain ⟨k,nd⟩ := labelled tq tq.2.1
  have sm := node_map sc nd
  intro u mu
  obtain ⟨z,mz,rfl⟩ := (h.members _ _).mp mu
  obtain ⟨j,mj,rfl⟩ := sm.1 _ mz
  have jω := V.omega_ord.1 _ nd.1 _ mj
  obtain ⟨p,mp,w,root,eq⟩ := mat.2 _ jω
  obtain ⟨_,v,mv,atv⟩ := root_coordinate sc g₀ mq tq mp root
  obtain ⟨l,nv⟩ := labelled tq mv
  have vm := node_map sc nv
  have ej := (map_at vm ((tq.2.2 _ mv).1 _ (sm.2 _ mj).2)).symm.trans (map_at vm atv)
  rw [h.ordered,ej,← eq]
  exact (mf.2 _ ((h.nat j).mpr jω)).2

theorem matrix_branch (sc : Scale V.toSets Φ N)
    (g₀ : Generic (InternalTree.order V.toSets κ Φ N) G₀)
    (h : BaseChange V W ι) {F : W.obj} (mat : GenericMatrix V G₀ W ι F)
    (mq : q ∈ G₀) (tq : InternalTree.Tree V.toSets κ Φ N q U s) :
    CofinalNodes V W ι U F := by
  intro i mi
  obtain ⟨p,mp,w,root,_⟩ := mat.2 i mi
  obtain ⟨T,t,tr,_,_⟩ := g₀.valid _ mp
  obtain ⟨z,mz,zp,zq⟩ := g₀.directed _ mp _ mq
  obtain ⟨B,r,tz,_,_⟩ := g₀.valid _ mz
  have mt := refined_domain tr tz zp.2.2 _ tz.2.1
  exact ⟨r,refined_domain tq tz zq.2.2 _ tz.2.1,matrix_root sc g₀ h mat mz tz,
    w,(tr.2.2 _ mt).1 _ ((root_value tr).mp root)⟩

end
end IU11121.Spectra.FreshRows
