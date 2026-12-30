import B2WideReflect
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



theorem wideCollapse.fixed (h : wideCollapse V P A T f k) (tr : V.isTrans Q)
    (sub : V.sub Q A) : ∀ x, V.mem x Q → V.app f x = x := by
  obtain ⟨B,t⟩ := V.cut Q (V.env f) (fun s => ¬V.atPair (s 1) (s 0) (s 0)) (by int16410)
  change ∀ x, V.mem x B ↔ V.mem x Q ∧ ¬V.atPair f x x at t
  intro x a
  by_contra ne
  have m := (t _).mpr ⟨a,fun e => ne (map_at h.maps.1 e)⟩
  obtain ⟨u,z,s'⟩ := V.laws.foundation _ (nonempty_set m)
  obtain ⟨v,e⟩ := (t _).mp z
  have each y (w : V.mem y u) : V.app f y = y := map_at h.maps.1
    (Classical.byContradiction (fun n => s' _ w ((t _).mpr ⟨tr _ v _ w,n⟩)))
  apply e
  have g := h.maps.1.2 _ (sub _ v)
  have p : V.app f u = u := by
    apply V.laws.ext
    intro y
    rw [h.graph.image (sub _ v)]
    constructor
    · rintro ⟨i,_,b,rfl⟩
      rwa [each _ b]
    intro w
    exact ⟨_,sub _ (tr _ v _ w),w,each _ w⟩
  have g' := g.2
  rwa [p] at g'

theorem wideCollapse.contained (h : wideCollapse V P A T f k)
    (u : V.mem X A) (tr : V.isTrans Q) (s' : V.sub Q A) (d : V.sub Q X) :
    V.sub Q (V.app f X) := by
  intro x e
  have a := (h.reflects (s' _ e) u).mpr (d _ e)
  rwa [h.fixed tr s' _ e] at a


end IU13B2.Dyadic.InternalTree.Loom
