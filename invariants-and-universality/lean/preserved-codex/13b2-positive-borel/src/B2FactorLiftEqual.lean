import B2FactorLiftSetup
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


variable {g₀ g₁ g₂ C C' P' p' h₀ h₁ N₁ N₂ E₀ F₀ S₀ : V.obj}
variable (y₀ : pairedLift V η H σ H' A B X T f I K Z P E F W p ℓ e N₁ N₂ T' W' p' ℓ')

include y₀ in
theorem pairedLift.equal (i : fiberIndex V I K f a D) (j₁ : fiberIndex V I K f b C)
    (m : V.Map g₀ D X) (n : V.Map g₁ C X) :
    fiberValue V p g₀ a = fiberValue V p g₁ b ↔
    fiberValue V p' g₀ (V.app e a) = fiberValue V p' g₁ (V.app e b) := by
  obtain ⟨t,L,u,v,l,v₀,v₁⟩ := y₀.near.joint i j₁
  obtain ⟨r,m₀,r₀⟩ := actual_seed_pull_function v₀.1 m
  obtain ⟨s',m₁,r₁⟩ := actual_seed_pull_function v₁.1 n
  have z x (w : V.mem x L) := seed_pull_function_read v₀.1 m m₀ r₀ w
  have h x (w : V.mem x L) := seed_pull_function_read v₁.1 n m₁ r₁ w
  have l' := y₀.index l
  rw [← y₀.near.reindex l i v₀ m₀ m z,← y₀.near.reindex l j₁ v₁ m₁ n h,
    ← y₀.far.reindex l' (y₀.index i) (y₀.change l i v₀) m₀ m z,
    ← y₀.far.reindex l' (y₀.index j₁) (y₀.change l j₁ v₁) m₁ n h,
    y₀.near.eqHit l m₀ m₁,y₀.far.eqHit l' m₀ m₁]
  exact y₀.hit l _

def factorRelation (V : ZFCModel.{0}) (W p e p' x y : V.obj) :=
  ∃ u, V.mem u W ∧ V.atPair p u x ∧ ∃ g a b t, u = V.ordered g a ∧ V.atPair e a b ∧
    t = V.ordered g b ∧ V.atPair p' t y

def liftedValues (V : ZFCModel.{0}) (X T T' I K f p e p' j : V.obj) :=
  V.Map j T T' ∧ V.InjOn j T ∧ ∀ a D g, fiberIndex V I K f a D → V.Map g D X →
    V.app j (fiberValue V p g a) = fiberValue V p' g (V.app e a)

include y₀ in
theorem pairedLift.point (i : fiberIndex V I K f a D) (m : V.Map g₀ D X) :
    factorRelation V W p e p' (fiberValue V p g₀ a) (fiberValue V p' g₀ (V.app e a)) :=
  ⟨_,y₀.near.rep i m,(y₀.near.map.2 _ (y₀.near.rep i m)).2,_,_,_,_,rfl,
    (y₀.side.arrow.1.2 _ (y₀.side.source _ y₀.names _ i.label)).2,rfl,
    (y₀.far.map.2 _ (y₀.far.rep (y₀.index i) m)).2⟩

end IU13B2.Dyadic.InternalTree.Loom
