import B2OwnShiftStretch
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


def soleValue (V : ZFCModel.{0}) (f x y : V.obj) :=
  V.atPair f x y ∧ ∀ z, V.atPair f x z → z = y

def parameterHull (V : ZFCModel.{0}) (K X A : V.obj) :=
  ∀ a, V.mem a A ↔ ∃ f x, V.mem f K ∧ V.mem x X ∧ soleValue V f x a

theorem upperOfGraph (u : V.atPair f x y) : V.mem y (V.sUnion (V.sUnion f)) :=
  (V.laws.union_spec _ _).mpr ⟨V.pair x y,(V.laws.union_spec _ _).mpr
    ⟨V.ordered x y,u,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,
    (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩

theorem parameterHull.exists_set (V : ZFCModel.{0}) (K X : V.obj) :
    ∃ A, parameterHull V K X A := by
  obtain ⟨A,q⟩ := V.cut (V.sUnion (V.sUnion (V.sUnion K))) (push K (V.env X))
    (fun s => ∃ f x, V.mem f (s 1) ∧ V.mem x (s 2) ∧ soleValue V f x (s 0))
    (by unfold soleValue; sets16410)
  refine ⟨A,fun a => (q a).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨f,x,k,_,d,_⟩
  exact upperOfGraph (f := V.sUnion K) (x := x)
    ((V.laws.union_spec _ _).mpr ⟨f,k,d⟩)

theorem soleValue.single (u : soleValue V f x y) (w : soleValue V f x z) : y = z :=
  w.2 _ u.1

theorem soleValue.fromMap (m : V.Map f X Y) (u : V.mem x X) :
    soleValue V f x (V.app f x) :=
  ⟨(m.2 _ u).2,fun _ p => (map_at m p).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
