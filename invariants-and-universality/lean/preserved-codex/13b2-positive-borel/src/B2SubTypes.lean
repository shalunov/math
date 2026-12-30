import B2RoleMatch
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

def replySubtype (V : ZFCModel.{0}) (Λ K L B m r : V.obj) :=
  (∃ κ μ a b, m = V.ordered κ a ∧ r = V.ordered μ b ∧ V.mem μ κ) ∧ roleMatch V Λ K L B m r

theorem replySubtype.relation (V : ZFCModel.{0}) (Λ K L B D : V.obj) :
    ∃ C, V.Rel D D C (replySubtype V Λ K L B) := by
  refine V.relate D D (push Λ (push K (push L (V.env B))))
    (fun s => replySubtype V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1)) ?_
  unfold replySubtype roleMatch
  sets16410

def tagSpec (V : ZFCModel.{0}) (o e ξ j K u α : V.obj) :=
  V.atPair K u α ∧ ∃ f m κ t p N pred g n v, u = V.ordered f m ∧
    m = V.ordered κ t ∧ t = V.ordered p N ∧ p = V.ordered pred g ∧
    g = V.ordered n v ∧ V.mem n o ∧ V.Map f n ξ ∧ (n = e → α = j)

theorem tagSpec.make (V : ZFCModel.{0}) (ξ j K S D Λ : V.obj) :
    ∃ R, ∀ f m α, V.atPair R (V.ordered f m) α ↔ V.mem f S ∧ V.mem m D ∧
      V.mem α Λ ∧ tagSpec V V.omega V.empty ξ j K (V.ordered f m) α := by
  obtain ⟨U,p⟩ := V.cartesian S D
  obtain ⟨R,h⟩ := V.relate U Λ (push V.omega (push V.empty (push ξ (push j (V.env K)))))
    (fun s => tagSpec V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1)) (by unfold tagSpec; sets16410)
  exact ⟨R,pairedRel p h⟩


end IU13B2.Dyadic.InternalTree.Loom
