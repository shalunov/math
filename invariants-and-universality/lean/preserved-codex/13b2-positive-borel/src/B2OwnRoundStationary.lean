import B2OwnRoundRetain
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



theorem oddRecord.stationary (s : oddRecord V B k L j z μ Y W₁ Z₁ ℓ)
    (v : upperPath V D B k δ W)
    (p : upperPath V D T i δ W) (u : upperPath V D X i' δ W)
    (r : sharedRank V B T ℓ) (q : sharedRank V B X ℓ)
    (o : V.Ordinal ℓ) (l : V.mem ℓ δ) (e : Elementary V T X f)
    (fix : ∀ i, V.mem i (V.succ ℓ) → V.app f i = i)
    (yt : V.mem (V.ordered μ Y) T) :
    V.app f (V.ordered μ Y) = V.ordered μ Y ∧ V.mem (V.ordered μ Y) X := by
  obtain ⟨A,ab,at₁,la,lt⟩ := r
  obtain ⟨C,cb,cx,g,h⟩ := q
  have db : V.mem δ B := v.fixed ▸ (v.arrow.1.2 _ v.height).1
  have dt : V.mem δ T := p.fixed ▸ (p.arrow.1.2 _ p.height).1
  have eq := v.tower.1.unique (v.target _ db _ l) o cb g ab la
  subst C
  have both : sharedRank V T X ℓ := ⟨A,at₁,cx,lt,h⟩
  obtain ⟨C,t',_,w,_,pt⟩ := both.kept p u e o l fix
  obtain ⟨ml,ya,_⟩ := s.2.2.belowWidth v o l ab la
  have yc := (p.tower.1.unique (p.target _ dt _ l) o at₁ lt t' w) ▸ ya
  have fm : V.app f (V.ordered μ Y) = V.ordered μ Y := by
    rw [e.ordered p.target u.target yt,pt _ yc,fix _ (below_top ml)]
  exact ⟨fm,fm ▸ (e.1.2 _ yt).1⟩

end IU13B2.Dyadic.InternalTree.Loom
