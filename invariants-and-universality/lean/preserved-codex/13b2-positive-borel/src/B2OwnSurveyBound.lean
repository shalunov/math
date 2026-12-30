import B2OwnSurveyQuery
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


structure surveyBank (V : ZFCModel.{0}) (κ H X : V.obj) (s : Nat → V.obj)
    (P R D : V.obj) : Prop where
  table : roomTable V κ (V.app H κ) X s R
  pair : V.Product V.omega κ P
  query : V.Rel (V.app H κ) (V.power P) D (survey V V.omega V.empty R)

theorem surveyBank.make (V : ZFCModel.{0}) (κ H X : V.obj) (s : Nat → V.obj) :
    ∃ P R D, surveyBank V κ H X s P R D := by
  obtain ⟨R,l⟩ := roomTable.make V κ (V.app H κ) X s
  obtain ⟨P,q⟩ := V.cartesian V.omega κ
  obtain ⟨D,t⟩ := survey.make V R (V.app H κ) (V.power P)
  exact ⟨_,_,_,l,q,t⟩

theorem shiftClosed.key (g : shiftClosed V i) (v : levels V κ H) (o : V.Ordinal κ)
    (d : V.mem i κ) (l : V.mem V.omega i) (w : V.mem m V.omega) (nw : V.mem n V.omega)
    (u : V.sub Y (V.app H i)) (p : V.Map P m Y) (q : V.Map Q m (V.succ n))
    (e : V.mem c (V.app H i)) :
    V.mem (surveyKey V c n m P Q) (V.app H i) := by
  have nn : V.sub V.omega (V.app H i) :=
    fun _ a => v.ordinals o (below_top d) _ ((ord_mem o d).1 _ l _ a)
  have t {x y} := g.ordered (x := x) (y := y) o l d v
  have small {A f} (a : V.sub A (V.app H i)) (b : V.Map f m A) :
      V.mem f (V.app H i) := by
    apply g.finite o l d v (finite_map w b)
    intro x h
    obtain ⟨k,y,rfl⟩ := b.1 _ h
    exact t (nn _ (V.omega_ord.1 _ w _ y)) (a _ (b.2 _ y).1)
  exact t e (t (nn _ nw) (t (nn _ w) (t (small u p)
    (small (fun _ a => nn _ (V.omega_ord.1 _ (V.laws.infinity.1.2 _ nw) _ a)) q))))

end IU13B2.Dyadic.InternalTree.Loom
