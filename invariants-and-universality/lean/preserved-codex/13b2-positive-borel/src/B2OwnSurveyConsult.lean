import B2OwnSurveyBound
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


theorem surveyBank.consult (r : surveyBank V κ H X s K R D)
    (u : V.sub J κ) (g : V.Map z (V.succ n) J) (w : V.mem n V.omega)
    (e : V.mem (surveyKey V c n m P Q) (V.app H κ))
    (p : maskRead V V.omega V.empty m n P Q z a) (b : V.atPair z n j)
    (d : V.mem (V.ordered c a) (V.app H κ)) :
    V.atPair D (surveyKey V c n m P Q) z ↔ roomAnswer V X s j c a := by
  have z₀ : V.Map z (V.succ n) κ := ⟨g.1,fun _ t => ⟨u _ (g.2 _ t).1,(g.2 _ t).2⟩⟩
  have h := finiteWord.bound r.pair (V.laws.infinity.1.2 _ w) z₀
  exact (r.query.2 _ _ e h).trans ((survey.read p g b).trans
    (r.table.2 _ _ d (pair_domain z₀ b).2))

theorem surveyBank.matching (r : surveyBank V κ H X s K R D)
    (u : V.sub J κ) (i₀ : V.mem i J) (w : V.mem n V.omega)
    (e : V.mem (surveyKey V c n m P Q) (V.app H i))
    (g : markedTuple V J i (V.succ n) z) (g' : markedTuple V J i (V.succ n) t₀)
    (a₀ : maskRead V V.omega V.empty m n P Q z a) (a₁ : V.atPair z n j)
    (b₀ : maskRead V V.omega V.empty m n P Q t₀ b) (b₁ : V.atPair t₀ n j')
    (ca : V.mem (V.ordered c a) (V.app H κ)) (cb : V.mem (V.ordered c b) (V.app H κ))
    (o : V.Ordinal κ) (v : levels V κ H) (k : rankAgreement V H D J) :
    roomAnswer V X s j c a ↔ roomAnswer V X s j' c b := by
  have h := v.mono o (at_top _ _) (u _ i₀) _ e
  exact (r.consult u g.1 w h a₀ a₁ ca).symm.trans
    ((k _ i₀ _ e _ (V.laws.infinity.1.2 _ w) _ _ g g').trans (r.consult u g'.1 w h b₀ b₁ cb))

end IU13B2.Dyadic.InternalTree.Loom
