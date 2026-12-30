import B2SectionHistoryRoot
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


structure readingStop (V : ZFCModel.{0}) (B Q D R W I J k m j X Y u v c e : V.obj) : Prop where
  index : V.mem m V.omega
  earlier : V.mem k V.omega
  pred : chartPred V I k m
  arrow : StageArrow V J k (V.succ m) j
  first : stageMediator V (V.app Q k) X (V.app D k) u (V.app R k) c
  second : stageMediator V (V.app Q m) Y (V.app D m) v (V.app R m) e
  left : V.sub B X
  right : V.sub B Y
  across : (k = m ∧ X = Y ∧ u = v ∧ c = e) ∨
    (V.mem k m ∧ ∃ E, V.atPair W k E ∧ readLag V E X c Y e)
  blocked : ∀ Y' U' E' E, V.mem Y' Y → V.sub B Y' →
    stageMediator V (V.app Q (V.succ m)) Y' (V.app D (V.succ m)) U' (V.app R (V.succ m)) E' →
    V.atPair W m E → ¬readLag V E Y e Y' E'

variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
include s₃ in
theorem stagePreparation.lastReading (b₀ : V.sub B (V.app D V.empty)) (r₀ : risingStock V W) :
    ∃ k m j X Y u v c e, readingStop V B Q D R W I J k m j X Y u v c e := by
  obtain ⟨Y,⟨m,_,G,v,e,mw,rfl,r,q,z⟩,w⟩ := (s₃.readRoot b₀ W).minimal s₃.root.target
  have t := s₃.collapsed.copy.placed.tree
  obtain ⟨k,p⟩ := t.pred _ mw
  obtain ⟨kw,early⟩ := p.early t.forward mw
  have nw := V.laws.infinity.1.2 _ mw
  obtain ⟨j,a⟩ := t.diagram.arrow _ _ kw nw (.inr p.1)
  obtain ⟨X,u,c,y⟩ := r.1 k ((V.mem_succ _ _).mpr early)
  obtain ⟨l₁,u₁⟩ := (s₃.readAtCode kw).mp (r.2.1 _ _ _ _ y).2
  obtain ⟨l₂,u₂⟩ := (s₃.readAtCode mw).mp (r.2.1 _ _ _ _ z).2
  refine ⟨_,_,_,_,_,_,_,_,_,mw,kw,p,a,u₁,u₂,l₁,l₂,?_,?_⟩
  · rcases early with a₀'|rfl
    · exact .inr ⟨a₀',r.2.2 _ _ _ _ _ _ _ _ y z a₀'⟩
    exact .inl ⟨rfl,q _ _ _ _ _ _ _ y z⟩
  intro Y' U' E' E ym by' a' h' l
  have b := r.next q r₀ z h' l
  have r' := r.append nw ((s₃.readAtCode nw).mpr ⟨by',a'⟩) b
  exact w _ ym ⟨_,_,_,_,_,nw,rfl,r',r.uniqueAppend q,readAppend.iff.mpr (.inr ⟨rfl,rfl,rfl,rfl⟩)⟩

end IU13B2.Dyadic.InternalTree.Loom
