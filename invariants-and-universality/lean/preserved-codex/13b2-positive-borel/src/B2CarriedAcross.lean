import B2CarriedRead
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


theorem widthGuard.regular (g : widthGuard V T V.omega w) :
    stageRegular V T w := by
  intro a h f t m b
  apply (g.2 _ h).1 f t m
  intro x u
  obtain ⟨i,v,y,k,z⟩ := b x u
  exact ⟨i,v,y,(map_at m k) ▸ (m.2 _ v).1,k,z⟩

theorem sharedRank.matchLevel {C : V.obj} (p : sharedRank V T B w)
    (s : stageTower V B) (a : segmentTower V T V.omega) (b : segmentTower V B V.omega)
    (o : V.Ordinal w) (x : V.mem w T) (y : V.mem w B)
    (e : widthGuard V T V.omega w) (g : widthGuard V B V.omega w)
    (r : V.isTrans T) (t : V.isTrans B)
    (q : V.mem χ w) (u : V.mem C T) (v : stageLevel V T χ C) :
    V.mem C B ∧ stageLevel V B χ C := by
  obtain ⟨Λ,lt,lb,l,k⟩ := p
  have first₀ := a _ x o e.1 (e.regular) _ lt l
  have second₀ := b _ y o g.1 (g.regular) _ lb k
  have i := ord_mem o q
  obtain ⟨A,z,j,_⟩ := s _ (t _ y _ q) i
  have r₁ := (first₀.2 _ ((l.ordinalSub o r x) _ q) i).2 C u v
  have r₂ := (second₀.2 _ ((k.ordinalSub o t y) _ q) i).2 A z j
  obtain ⟨_,_,_,_,uniq,_⟩ := first₀.1 _ ((l.ordinalSub o r x) _ q) i
  have eq := (uniq C r₁.1 r₁.2).trans (uniq A r₂.1 r₂.2).symm
  exact eq.symm ▸ And.intro z j

end IU13B2.Dyadic.InternalTree.Loom
