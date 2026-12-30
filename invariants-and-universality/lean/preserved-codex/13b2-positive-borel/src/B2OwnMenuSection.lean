import B2OwnMenuContinuation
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



def containsTagged (V : ZFCModel.{0}) (T n u v P : V.obj) :=
  ∀ r, V.mem r T → ∀ b, ∀ a, ∀ w,
    r = V.ordered n b → b = V.ordered u a → a = V.ordered v w → V.mem w P

def localContainsTagged (V : ZFCModel.{0}) (D T n u v P : V.obj) :=
  ∀ r, V.mem r T → ∀ b, V.mem b D → ∀ a, V.mem a D → ∀ w, V.mem w D →
    r = V.ordered n b → b = V.ordered u a → a = V.ordered v w → V.mem w P

theorem localContainsTagged.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun D s => localContainsTagged V D (s 0) (s 1) (s 2) (s 3) (s 4)) := by
  unfold localContainsTagged
  repeat' first | apply relativeTicket.inside | apply relativeTicket.each | apply relativeTicket.imp |
    apply relativeTicket.pair | apply relativeTicket.mem

theorem localContainsTagged.shift
    (a : V.isTrans D) (b : V.isTrans B) (e : Elementary V D B i)
    (xt : V.mem X D) (pd : V.mem P D) (nd : V.mem n D) (ud : V.mem u D) (vd : V.mem v D)
    (law : localContainsTagged V D X n u v P) :
    containsTagged V (V.app i X) (V.app i n) (V.app i u) (V.app i v) (V.app i P) := by
  have s : localContainsTagged V B (V.app i X) (V.app i n) (V.app i u) (V.app i v) (V.app i P) :=
    ((innerEmbedding.ofFull e a b).read (localContainsTagged.ticket V)
      (push X (push n (push u (push v (push P (V.env P))))))
      (by rintro (_|_|_|_|_|n); exact xt; exact nd; exact ud; exact vd; exact pd; exact pd)).mp law
  rintro _ z _ _ _ rfl rfl rfl
  have split {x y} := @sharp_ambient_ordered_mem_fields V _ x y b
  have v₀ := (split (b _ (e.1.2 _ xt).1 _ z)).2
  have v₁ := (split v₀).2
  exact s _ z _ v₀ _ v₁ _ (split v₁).2 rfl rfl rfl

end IU13B2.Dyadic.InternalTree.Loom
