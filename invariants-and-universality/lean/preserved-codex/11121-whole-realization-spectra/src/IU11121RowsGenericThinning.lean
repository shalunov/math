import IU11121RowsApproached
import IU11121RowsTapeThinning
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

theorem generic_thinning (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) (nn : Norms V.toSets T p)
    (sq : V.Product V.omega V.omega J) (law : Data V J Z b c g μ)
    (pos : IU11121.Positive V.toSets b μ A)
    (live : ∀ x, V.mem x A → LiveTape V κ N p T x) :
    ∃ q, InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q p ∧
      ∀ {G₀ : Set V.obj}, Generic (InternalTree.order V.toSets κ Φ N) G₀ → q ∈ G₀ →
      ∀ {W : ZFCModel.{0}} {ι : V.obj → W.obj}, BaseChange V W ι → ∀ F Z₁,
      GenericMatrix V G₀ W ι F → Space W (ι J) Z₁ →
      ∃ w, W.mem w Z₁ ∧ Adherent W (ι J) (ι A) w ∧ MatchesTape W (ι p) (ι T) F w := by
  obtain ⟨q,U,v,cq,ref,tq,hits⟩ := positive_thinning std sc tree nn sq law pos live
  obtain ⟨R,rr⟩ := V.relate U A (push p (V.env T))
    (fun z => MatchesTape V (z 2) (z 3) (z 0) (z 1)) (by apply matchesTapeD std)
  change V.Rel U A R (MatchesTape V p T) at rr
  refine ⟨q,cq,ref,?_⟩
  intro G₀ gen mq W ι h F Z₁ mat sp
  have az : W.sub (ι A) Z₁ := by
    intro u mu
    obtain ⟨a,ma,rfl⟩ := (h.members _ _).mp mu
    apply (sp _).mpr
    rw [← h.two]
    exact h.map ((law.alg.1 _).mp (law.sub pos.1 _ ma))
  obtain ⟨w,mw,adh,ap⟩ := matrix_witness sp az (U:=ι U) (F:=F) (R:=ι R) (by
    intro i mi
    obtain ⟨k,mk,rfl⟩ := h.naturals mi
    obtain ⟨s,ms,sf,y,sy⟩ := matrix_branch sc gen h mat mq tq k mk
    obtain ⟨x,mx,hit⟩ := hits s ms
    exact ⟨_,(h.mem _ _).mpr ms,sf,⟨_,(h.edge _ _ _).mpr sy⟩,_,
      (h.mem _ _).mpr mx,(h.edge _ _ _).mpr ((rr.2 _ _ ms mx).mpr hit)⟩)
  exact ⟨w,mw,adh,approached_matches sc sq law.alg.1 (law.sub pos.1) tree tq rr
    gen h mat mq ((sp _).mp mw) ap⟩

end
end IU11121.Spectra.FreshRows
