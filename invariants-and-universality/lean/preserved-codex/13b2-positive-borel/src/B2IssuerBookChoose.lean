import B2IssuerBookRow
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

def localIssuers (V : ZFCModel.{0}) (L I J W : V.obj) :=
  ∀ k m j, V.mem k V.omega → V.mem m V.omega → chartPred V I k m →
    StageArrow V J k (V.succ m) j → ∃ G₁ C B N μ ℓ J₁ K η E,
    internalIssuer V L W G₁ k m j C B N μ ℓ J₁ K η E

theorem fixedFrame.uniformIssuers (r : fixedFrame V L I J U F) (h : localIssuers V L I J W) :
    ∃ G₁, Count V G₁ ∧ issuedEdges V L I J W G₁ := by
  have rule := chartWitness (issuerRow.definable (V:=V) 0 1 2 3 4 5 6)
  obtain ⟨P,A,T,f,c,b,params,q,a⟩ := ((chartRules.available V).both rule).realize [V.omega,W,L,J]
  have t : chartHull V P A T f := ⟨c,b,q⟩
  refine ⟨A,c.hull.count,?_⟩
  intro k m j kw mw pred ar
  have nw := V.laws.infinity.1.2 _ mw
  have u := r.diagram.admissible _ _ _ kw nw (.inr pred.1) ar
  have e : ∃ z, issuerRow V z V.omega W L J k m := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,d⟩ := h k m j kw mw pred ar
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,(r.levels.2 _ kw).2,(r.levels.2 _ mw).2,
      (r.levels.2 _ nw).2,ar,rfl,d.test u.1 (r.diagram.ranks _ kw)⟩
  obtain ⟨z,v,s⟩ := a (push V.omega (push W (push L (push J (push k (V.env m)))))) (by
    rintro (_|_|_|_|_|l)
    · exact params V.omega (by simp)
    · exact params W (by simp)
    · exact params L (by simp)
    · exact params J (by simp)
    · exact b _ kw
    exact b _ mw) e
  change issuerRow V z V.omega W L J k m at s
  obtain ⟨_,X,Y,Z,j',C,B,N,μ,ℓ,J₁,K,η,E,rfl,d₁,d₂,d₃,a₁,rfl,i⟩ := s
  obtain rfl := r.diagram.unique _ _ _ _ ar a₁
  rw [← map_at r.levels d₁,← map_at r.levels d₂,← map_at r.levels d₃] at i
  exact ⟨_,_,_,_,_,_,_,_,_,i.restore u.1 t v⟩

end IU13B2.Dyadic.InternalTree.Loom
