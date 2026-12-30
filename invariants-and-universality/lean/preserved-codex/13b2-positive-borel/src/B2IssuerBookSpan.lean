import B2ShiftPlanActual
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


variable {C J₁ O₁ U₁ F₁ ω₁ ζ : V.obj}

def spanGraph (V : ZFCModel.{0}) (X Y j I : V.obj) :=
  ∀ y, V.mem y Y → (∃ x, V.mem x X ∧ V.atPair j x y) ∨
    ∃ g t r, V.mem g X ∧ V.mem t I ∧ V.mem t Y ∧ V.atPair j g r ∧
      V.atPair r t y ∧ ∀ b, V.atPair r t b → b = y

theorem spanGraph.definable (x y j i : Nat) :
    V.D (fun s => spanGraph V (s x) (s y) (s j) (s i)) := by
  unfold spanGraph
  sets16410

theorem spanGraph.iff (m : V.Map j X Y) :
    spanGraph V X Y j I ↔ NominalSpan V X Y j I := by
  constructor
  · intro h y n
    rcases h _ n with ⟨x,a,b⟩|⟨g,t,r,u,v,w,k,p,q⟩
    · exact .inl ⟨x,a,map_at m b⟩
    rw [← map_at m k] at p q
    exact .inr ⟨g,t,u,v,w,p,q⟩
  intro h y n
  rcases h _ n with ⟨x,a,rfl⟩|⟨g,t,u,v,w,p,q⟩
  · exact .inl ⟨x,a,(m.2 _ a).2⟩
  exact .inr ⟨g,t,_,u,v,w,(m.2 _ u).2,p,q⟩

def issuerCoreGraph (V : ZFCModel.{0}) (ω₁ C B N μ ℓ J₁ K : V.obj) :=
  V.isTrans C ∧ V.isTrans B ∧ V.Map N C B ∧
  (∀ a, V.mem a J₁ ↔ (∃ n, V.mem n ω₁ ∧ LevyGraph V a n ℓ) ∧ DistinctSeedCoordinates V a) ∧
  fixedPure V K ∧ V.mem μ C ∧ V.mem K C ∧
  (∃ x, V.atPair N K x ∧ V.sub J₁ x) ∧ (∃ x, V.atPair N μ x ∧ V.sub ℓ x) ∧
  V.mem ℓ B ∧ spanGraph V C B N J₁

theorem issuerCoreGraph.definable (ω c b n m l i k : Nat) :
    V.D (fun s => issuerCoreGraph V (s ω) (s c) (s b) (s n) (s m) (s l) (s i) (s k)) := by
  unfold issuerCoreGraph IU16410.Sets.isTrans LevyGraph DistinctSeedCoordinates fixedPure spanGraph
  sets16410

end IU13B2.Dyadic.InternalTree.Loom
