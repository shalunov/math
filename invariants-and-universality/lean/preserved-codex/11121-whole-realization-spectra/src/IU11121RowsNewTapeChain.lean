import IU11121RowsBoardRule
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

theorem match_back (bc : BaseChange V W ι)
    (tr : InternalTree.Tree V.toSets κ Φ N p T r) (nd : Node V.toSets κ N s k)
    (cut : TapeCut V κ N K l) (kl : V.sub k l) (wm : V.Map w K V.two)
    (mw : W.Map H₁ (ι J) W.two)
    (eq : ∀ i, W.mem i (ι K) → W.app (ι w) i = W.app H₁ i)
    (m : MatchesTape W (ι p) (ι T) (ι s) H₁) :
    MatchesTape V p T s w := by
  obtain ⟨_,mf⟩ := nd.2.1
  intro t i n g P y mt ts ct sy j a ya neg
  have ml := (pair_domain mf sy).1
  have my := nd.2.2 _ ml
  rw [map_at mf sy] at my
  have mk := cut _ _ (kl _ ml) (pair_domain my ya).1
  have q := m _ _ _ _ _ _ ((bc.mem _ _).mpr mt) ((bc.sub _ _).mpr ts)
    (bc.cell_up tr mt ct) ((bc.edge _ _ _).mpr sy) _ _ ((bc.edge _ _ _).mpr ya)
    (fun e => neg ((bc.edge _ _ _).mp e))
  have e := eq _ ((bc.mem _ _).mpr mk)
  rw [bc.app wm mk,bc.ordered,map_at mw q] at e
  exact bc.inject e ▸ (wm.2 _ mk).2

theorem new_tape_chain (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (bc : BaseChange V W ι) (sq : V.Product V.omega V.omega J)
    (tr : InternalTree.Tree V.toSets κ Φ N p T r)
    (mw : W.Map H₁ (ι J) W.two) (ms : V.mem s T) (mv : V.mem v T)
    (ns : Node V.toSets κ N s k) (nv : Node V.toSets κ N v l)
    (hs : MatchesTape W (ι p) (ι T) (ι s) H₁)
    (hv : MatchesTape W (ι p) (ι T) (ι v) H₁) (kl : V.sub k l) :
    V.sub s v := by
  obtain ⟨K,fk,_,cut⟩ := tape_cut sc sq κ ⟨_,nv.1⟩ (finite_zero V J)
  obtain ⟨t,mt,eq⟩ := restrict_map mw ((bc.sub _ _).mpr fk.1)
  rw [← bc.two] at mt
  obtain ⟨w,wm,rfl⟩ := bc.finite_map (bc.finite fk.2) mt
  exact tape_chain std sc tr wm ms mv ns nv
    (match_back bc tr ns cut kl wm mw eq hs)
    (match_back bc tr nv cut (fun _ m => m) wm mw eq hv) kl

end
end IU11121.Spectra.FreshRows
