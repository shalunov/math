import B2RegularFoldLocal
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


structure rankMargin (V : ZFCModel.{0}) (X B D α : V.obj) : Prop where
  trans : V.isTrans B
  small : V.isTrans D
  closure : regularClosure V B V.omega
  lower : regularClosure V D V.omega
  height : V.mem α B
  ord : V.Ordinal α
  level : stageLevel V B α D
  strict : V.mem D B
  lowerRank : ∀ w, V.mem w α → V.Ordinal w → ∃ C, V.mem C X ∧ stageLevel V X w C ∧
    V.mem C D ∧ stageLevel V D w C ∧ stageLevel V B w C

theorem rankMargin.make (x : V.isTrans X) (t : stageTower V X)
    (s₁ : segmentTower V X V.omega) (s₂ : segmentClosure V X V.omega)
    (m : V.mem θ X) (o : V.Ordinal θ) (h : stageRegular V X θ)
    (b : V.mem B X) (l : stageLevel V X θ B)
    (u : V.mem α X) (p₀ : V.Ordinal α) (g : stageRegular V X α)
    (d : V.mem D X) (r : stageLevel V X α D) (w : V.mem V.omega α) (e : V.mem α θ) :
    rankMargin V X B D α := by
  have wt := o.1 _ e _ w
  have y := (s₁ _ m o wt h _ b l).2
  have a := l.ordinalSub o x m _ e
  obtain ⟨f,j⟩ := (y _ a p₀).2 D d r
  obtain ⟨_,_,_,tb,hb,_⟩ := t _ m o
  obtain ⟨_,_,_,td,hd,_⟩ := t _ u p₀
  refine ⟨(hb _ b l).symm ▸ tb,(hd _ d r).symm ▸ td,s₂ _ m o wt h _ b l,
    s₂ _ u p₀ w g _ d r,a,p₀,j,f,?_⟩
  intro k q z
  obtain ⟨C,c,v,_⟩ := t _ (x _ u _ q) z
  obtain ⟨a₁,a₂⟩ := ((s₁ _ u p₀ w g _ d r).2 _ (r.ordinalSub p₀ x u _ q) z).2 _ c v
  exact ⟨C,c,v,a₁,a₂,((y _ (l.ordinalSub o x m _ (o.1 _ e _ q)) z).2 _ c v).2⟩

end IU13B2.Dyadic.InternalTree.Loom
