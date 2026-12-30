import B2OwnReplyAcross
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



theorem returnLaw.answer (law : returnLaw V D (readKit G) δ Q c)
    (s : chartLists V D) (d : V.mem δ D) (o : V.Ordinal δ)
    (rd : V.mem ρ δ) (rx : V.mem R D) (lev : stageLevel V D ρ R)
    (mr : V.mem m R) (a : m = V.ordered κ (V.ordered y N))
    (kd : V.mem κ δ) (ck : V.mem χ κ)
    (cell : lowerRequest V D (readKit G) ν Y χ z) (hit : V.atPair N c z) :
    V.atPair Q m (V.ordered ν Y) := by
  subst m
  have split {x y} := @sharp_ambient_ordered_mem_fields V _ x y s.trans
  have v := (split (s.trans _ rx _ mr)).2
  have g := split v
  have cd := o.1 _ kd _ ck
  have nd := o.1 _ cd _ cell.1.1
  have u := s.trans _ d _ nd
  obtain ⟨_,_,_,_,_,_,_,t,_,r,_⟩ := cell.1
  have y₁ := s.trans _ t _ r
  exact law _ rd _ rx lev _ mr _ kd _ v _ g.1 _ g.2 rfl rfl _ u _ y₁ _ ck _
    (split (s.trans _ g.2 _ hit)).2 _ (s.insert.pairs s.trans s.omega _ _ u y₁) rfl cell hit


end IU13B2.Dyadic.InternalTree.Loom
