import B2DistantWindow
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


theorem upperPath.lower (p : upperPath V D T i δ W)
    (a : Inaccessible V σ) (sd : V.mem σ δ) (es : V.mem η σ)
    (mt : V.mem A T) (lev : stageLevel V T η A) :
    V.mem A (V.app i (V.app W σ)) ∧ stageLevel V (V.app i (V.app W σ)) η A ∧
      V.mem η (V.app i (V.app W σ)) := by
  obtain ⟨d,g,s,m,f⟩ := p.level a sd
  have o := ord_mem p.root.large.1.1 d
  have q : V.mem (V.app i σ) T := (p.arrow.1.2 _ (p.source _ p.height _ sd)).1
  have t := f.ordinalSub o p.target q _ (s _ es)
  exact ⟨((p.tower.2 _ q o g.1 g.regular _ m f).2 _ t (ord_mem a.1.1 es)).2 A mt lev |>.1,
    ((p.tower.2 _ q o g.1 g.regular _ m f).2 _ t (ord_mem a.1.1 es)).2 A mt lev |>.2,t⟩

theorem upperPath.expand (p : upperPath V D T i δ W)
    (a : Inaccessible V σ) (sd : V.mem σ δ)
    (x : V.mem w (V.app i (V.app W σ))) (o : V.Ordinal w)
    (b : V.mem A (V.app i (V.app W σ))) (l : stageLevel V (V.app i (V.app W σ)) w A) :
    V.mem A T ∧ stageLevel V T w A := by
  obtain ⟨d,g,_,m,f⟩ := p.level a sd
  have e := ord_mem p.root.large.1.1 d
  have q := (p.arrow.1.2 _ (p.source _ p.height _ sd)).1
  have s := p.tower.2 _ q e g.1 g.regular _ m f
  obtain ⟨A',u,r,_⟩ := p.tower.1 _ (p.target _ m _ x) o
  obtain ⟨u',r'⟩ := (s.2 _ x o).2 A' u r
  rw [s.1.unique x o b l u' r']
  exact ⟨u,r⟩

end IU13B2.Dyadic.InternalTree.Loom
