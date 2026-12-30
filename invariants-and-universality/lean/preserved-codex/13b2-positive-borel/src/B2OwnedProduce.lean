import B2OwnedIssuer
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


theorem upperPath.issue (p : upperPath V D T i δ W)
    (a : Inaccessible V σ) (sd : V.mem σ δ)
    (b : Inaccessible V ρ) (rd : V.mem ρ δ) (sr : V.mem σ ρ)
    (req : stretches V T δ V.omega μ Y Z₂ χ z)
    (ws : V.mem w σ) (mw : V.mem μ w) (cw : V.mem χ w) (gw : widthGuard V T V.omega w)
    (es : V.mem η σ) (g : widthGuard V T V.omega η)
    (m : V.mem μ η) (at₁ : V.mem A T) (e : stageLevel V T η A)
    (iy : V.mem Y A) :
    ∃ S : returnData V, ownedIssuer V T (V.app i (V.app W σ)) A μ w S ∧ V.atPair (V.app S.f Y) Z₂ z := by
  have y := (p.lower a sd es at₁ e).1
  have tr := p.arrow.transitive p.source p.target
    (p.root.contains _ (column_level p.root.base sd))
    (p.root.base.trans p.root.large.1.1 (below_top sd))
  obtain ⟨x,g₀,s,m₁,f⟩ := p.level a sd
  obtain ⟨x',g',_,m',f'⟩ := p.level b rd
  have bridge := (p.arrow.mem_iff (p.source _ p.height _ sd) (p.source _ p.height _ rd)).mpr sr
  have ans := req _ x g₀ _ x' bridge g' _ (s _ ws) mw cw gw _ m₁ f (tr _ y _ iy) _ m' f'
  have v := p.root.base
  have q := (v.2 _ (below_top rd) (V.app W σ)).mpr ⟨_,sr,fun _ e => e⟩
  have iv := (p.arrow.mem_iff (p.root.contains _ (column_level v sd))
    (p.root.contains _ (column_level v rd))).mpr q
  have big := p.window b rd
  have d : V.mem δ T := p.fixed ▸ (p.arrow.1.2 _ p.height).1
  have ed := p.root.large.1.1.1 _ sd _ es
  exact ans.issue big.1 (p.window a sd).1 iv big.2.1 (p.target _ m') p.owned ed g
    m y e iy (p.target _ d _ ed) p.target (ord_mem p.root.large.1.1 ed)

end IU13B2.Dyadic.InternalTree.Loom
