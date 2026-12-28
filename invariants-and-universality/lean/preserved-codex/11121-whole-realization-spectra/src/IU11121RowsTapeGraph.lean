import IU11121RowsNewTapeChain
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

theorem Matched.node_sub (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tr : InternalTree.Tree V.toSets κ Φ N p T r)
    (gen : Generic (InternalTree.order V.toSets κ Φ N) G₀)
    (bc : BaseChange V W ι) (mat : GenericMatrix V G₀ W ι T₁)
    (mp : p ∈ G₀) (sq : V.Product V.omega V.omega J) (mw : W.Map H₁ (ι J) W.two)
    (hit : MatchesTape W (ι p) (ι T) T₁ H₁)
    (ms : W.mem E₁ (ι T)) (mt : MatchesTape W (ι p) (ι T) E₁ H₁) :
    W.sub E₁ T₁ := by
  obtain ⟨s,hs,rfl⟩ := (bc.members _ _).mp ms
  obtain ⟨k,ns⟩ := labelled tr hs
  obtain ⟨v,mv,sf,y,vk⟩ := matrix_branch sc gen bc mat mp tr k ns.1
  obtain ⟨l,nv⟩ := labelled tr mv
  obtain ⟨_,mm⟩ := nv.2.1
  have kl := (ord_mem V.omega_ord nv.1).1 _ (pair_domain mm vk).1
  have sub := new_tape_chain std sc bc sq tr mw hs mv ns nv mt (hit.initial sf) kl
  exact join_sub (V:=W) ((bc.sub _ _).mpr sub) sf

theorem Matched.graph (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tr : InternalTree.Tree V.toSets κ Φ N p T r)
    (gen : Generic (InternalTree.order V.toSets κ Φ N) G₀)
    (bc : BaseChange V W ι) (mat : GenericMatrix V G₀ W ι T₁)
    (mp : p ∈ G₀) (sq : V.Product V.omega V.omega J) (mw : W.Map H₁ (ι J) W.two)
    (hit : MatchesTape W (ι p) (ι T) T₁ H₁)
    (z : W.obj) :
    W.mem z T₁ ↔ ∃ s, W.mem s (ι T) ∧ W.mem z s ∧ MatchesTape W (ι p) (ι T) s H₁ := by
  constructor
  · intro m
    obtain ⟨_,mf⟩ := mat.1
    obtain ⟨a,ma,rfl⟩ := mf.1 _ m
    obtain ⟨i,mi,rfl⟩ := bc.naturals ma
    obtain ⟨s,ms,sf,y,sy⟩ := matrix_branch sc gen bc mat mp tr i mi
    have e := (bc.edge _ _ _).mpr sy
    rw [map_at mf (sf _ e)]
    exact ⟨_,(bc.mem _ _).mpr ms,e,hit.initial sf⟩
  rintro ⟨s,ms,mz,mt⟩
  exact Matched.node_sub std sc tr gen bc mat mp sq mw hit ms mt _ mz

end
end IU11121.Spectra.FreshRows
