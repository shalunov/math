import B2OwnSurveyHorizontal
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


structure surveyedShift (V : ZFCModel.{0}) (κ H γ β B X Y K J U N Z F T π L A : V.obj)
    (s t : Nat → V.obj) (tests : List Formula) : Prop
    extends roomStretch V κ H β B X Y K J U N Z F T π L A s t tests where
  agreement : surveyed V κ H β B X s J
  lettersLow : V.mem V.omega β
  aboveMark : V.mem γ β
  mark : V.sub B γ
  cap : V.mem β κ
  oldOrd : V.sub κ X

variable (h : Inaccessible V κ) (v : levels V κ H)
local notation "W₁" => rankModel h v

theorem omegaOneGood.surveyed_shift (p : omegaOneGood V κ) {γ B : (W₁).obj}
    (o : (W₁).Ordinal γ) (a : (W₁).sub B γ) (tests : List Formula) :
    ∃ β X Y K J U N Z F T π L A s t,
      surveyedShift V κ H γ.val β B.val X Y K J U N Z F T π L A s t tests := by
  have g := ordinal_in_actual_rank h.1.1 v (at_top _ _) ((RankSets.ordinal_iff h v γ).mp o) γ.property
  have b := (RankSets.sub_iff h v _ _).mp a
  obtain ⟨X,l,_,_,sub,_⟩ := sharp_actual_em_history_level b h.1.1 g
  obtain ⟨s,K,r⟩ := markedRoom.source h v p o a l
  have inside := cutoff_within h v B X l
  obtain ⟨d,c,x,y⟩ := p.upper h g h.2.1
  obtain ⟨β,e,t,z⟩ := r.low p h v inside c
  obtain ⟨Q,R,D,bank⟩ := surveyBank.make V κ H X s
  obtain ⟨f,m,_⟩ := sub_bound (show V.sub κ κ from fun _ b => b)
  obtain ⟨Y,J,U,N,Z,F,T,π,L,A,t₀,w,u,k⟩ := p.rooms h v e sub inside r tests m D
  exact ⟨β,X,Y,K,J,U,N,Z,F,T,π,L,A,s,t₀,w,
    ⟨h,v,inside,z 0,fun _ b => ⟨(u _ b).1,(u _ b).2.1,(u _ b).2.2.1⟩,w.sub,_,_,_,bank,k⟩,
    (ord_mem h.1.1 e).1 _ t _ y,(ord_mem h.1.1 e).1 _ t _ x,b,e,sub⟩

end IU13B2.Dyadic.InternalTree.Loom
