import B2DecodeRecover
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



variable {C M₀ D₀ I₀ E₀ F₀ : V.obj}

theorem stageRecords.acquire (z : stageRecords V D C)
    (r : Elementary V P D e) (a : V.isTrans P) (d : V.isTrans D)
    (a₀ : V.mem A P) (i₀ : V.mem I P) (k₀ : V.mem K P)
    (e₀ : V.mem E P) (f₀ : V.mem F P)
    (b : V.mem (V.app e A) C) (u : V.mem (V.app e I) C) :
    stageRecord V P A I K E F :=
  (stageRecord.shift r a d a₀ i₀ k₀ e₀ f₀).mpr (z _ b _ u _ (r.1.2 _ k₀).1 _
    (r.1.2 _ e₀).1 _ (r.1.2 _ f₀).1)

theorem stageRecords.cross (z : stageRecords V D C)
    (r : Elementary V P D e) (a : V.isTrans P) (d : V.isTrans D)
    (a₀ : V.mem A P) (i₀ : V.mem I P) (k₀ : V.mem K P)
    (e₀ : V.mem E P) (f₀ : V.mem F P)
    (b : V.mem (V.app e A) C) (u : V.mem (V.app e I) C)
    (c : returnCut V A k ℓ i I K E F W q B f L j)
    (e₁ : Elementary V X Y i) (x : V.isTrans X) (y : V.isTrans Y)
    (m : V.mem k A) (p : V.mem A X) (s' : stageSquare V X k A) :
    V.mem L P ∧ V.mem B P ∧ V.mem j P ∧ stageSquare V Y ℓ P := by
  have rec' := z.acquire r a d a₀ i₀ k₀ e₀ f₀ b u
  obtain ⟨v,w,t⟩ := rec'.recovers c.target c.classes
  exact ⟨v,w,t,fun _ h g => a _ w _ (c.readSquare e₁ x y m p s' _ h g)⟩

theorem stageSquare.uncode (r : stageSquare V Y ℓ P)
    (o : V.Ordinal ℓ) (l : V.mem ℓ P) (d : stageDecoder V P)
    (h : ordinalCode V ℓ R T u) (t : V.isTrans T) (s' : V.mem R Y) :
    V.mem T P ∧ V.mem u P :=
  d.fromCode o l h t (r _ s' h.square)

end IU13B2.Dyadic.InternalTree.Loom
