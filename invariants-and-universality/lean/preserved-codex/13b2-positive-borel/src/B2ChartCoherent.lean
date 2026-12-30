import B2ChartCompare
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


/-- The length increases, the old index sequence is a prefix and each
    retained row extends after applying exactly the arrow at the endpoints. -/
def chartTransport (V : ZFCModel.{0}) (j a b : V.obj) :=
  ∃ n p g m q d, AttemptShape V a n p g ∧ AttemptShape V b m q d ∧
    V.mem n m ∧ V.sub p q ∧ ∀ i σ, V.atPair g i σ →
      ∃ τ, V.atPair d i τ ∧ ∀ x y, V.atPair σ x y → ∃ z, V.atPair j y z ∧ V.atPair τ x z

theorem chartRoster.coherent (r : chartRoster V L I J f E π R W)
    (c : chartCopy V L I J U F P A T f π R) (e : chartEnum V (V.app f L) T E)
    (kw : V.mem k V.omega) (lw : V.mem ℓ V.omega)
    (kl : V.atPair I k ℓ) (j₁ : StageArrow V J k ℓ j) :
    chartTransport V j (V.app W k) (V.app W ℓ) := by
  obtain ⟨n,p,g,a,j₀,ρ,Q,b,x,y,l,_,_,_,rb,o,t⟩ := r.2 _ kw
  obtain ⟨m,q,d,a',j',ρ',Q',b',x',y',l',_,_,_,rb',o',t'⟩ := r.2 _ lw
  rw [← map_at c.run.domain.choose_spec rb] at t
  rw [← map_at c.run.domain.choose_spec rb'] at t'
  have s : AttemptShape V (V.app W k) n p g := ⟨_,x,y⟩
  have s' : AttemptShape V (V.app W ℓ) m q d := ⟨_,x',y'⟩
  obtain ⟨nm,pq⟩ := l.prefix l' c.placed.tree kl
  have v := (actual_attempt_shape_rows o s).1
  have u := (actual_attempt_shape_rows o' s').1
  have j₂ := (c.placed.tree.orig.admissible _ _ _ kw lw (.inr kl) j₁).1
  refine ⟨_,_,_,_,_,_,s,s',nm,pq,?_⟩
  intro i σ z
  obtain ⟨k',h⟩ := (v i).mpr ⟨_,z⟩
  obtain ⟨τ,w⟩ := (u i).mp ⟨_,pq _ h⟩
  have ik := ((l.collapse c.placed kw).2.2.2.2.2 _).mpr ⟨_,h⟩
  refine ⟨τ,w,?_⟩
  intro a b p₀
  obtain ⟨bk,m₁⟩ := c.extendRow e kw lw kl j₁ ik nm l'.1 (t _ _ z) (t' _ _ w) p₀
  exact ⟨_,(j₂.2 _ bk).2,m₁⟩


end IU13B2.Dyadic.InternalTree.Loom
