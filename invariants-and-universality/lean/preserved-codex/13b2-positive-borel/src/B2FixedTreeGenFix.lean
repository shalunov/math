import B2FixedTreeGenSupport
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

theorem fixedCollapsePoint (m : V.Map f B T) (o : V.Onto f B T)
    (t : V.isTrans T) (r : ∀ x y, V.mem x B → V.mem y B →
      (V.mem (V.app f x) (V.app f y) ↔ V.mem x y))
    (b : V.mem x B) (s : V.sub x B) (a : ∀ y, V.mem y x → V.app f y = y) :
    V.app f x = x := by
  apply V.laws.ext
  intro z
  constructor
  · intro v
    obtain ⟨y,u,rfl⟩ := o _ (t _ (m.2 _ b).1 _ v)
    have g := (r _ _ u b).mp v
    rwa [a _ g]
  intro v
  have l := (r _ _ (s _ v) b).mpr v
  rwa [a _ v] at l

theorem fixedCollapseInitial (m : V.Map f B T) (o : V.Onto f B T)
    (t : V.isTrans T) (r : ∀ x y, V.mem x B → V.mem y B →
      (V.mem (V.app f x) (V.app f y) ↔ V.mem x y))
    (l : V.isTrans ℓ) (s : V.sub ℓ B) :
    ∀ x, V.mem x ℓ → V.app f x = x := by
  obtain ⟨S,u⟩ := V.cut ℓ (V.env f) (fun v => ¬ V.atPair (v 1) (v 0) (v 0)) (by sets16410)
  change ∀ x, V.mem x S ↔ V.mem x ℓ ∧ ¬ V.atPair f x x at u
  intro x w
  by_contra d
  have bad := (u _).mpr ⟨w,fun h => d (map_at m h)⟩
  obtain ⟨y,v,k⟩ := V.laws.foundation S (nonempty_set bad)
  obtain ⟨p,q⟩ := (u _).mp v
  have g := (m.2 _ (s _ p)).2
  have eq := fixedCollapsePoint m o t r (s _ p) (fun _ j => s _ (l _ p _ j)) (by
    intro z h
    apply map_at m
    by_contra no
    exact k _ h ((u _).mpr ⟨l _ p _ h,no⟩))
  rw [eq] at g
  exact q g

end IU13B2.Dyadic.InternalTree.Loom
