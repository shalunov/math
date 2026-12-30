import B2OwnRoundStationary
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


variable {X₁ j₁ i₁ B' f₁ p₂ k₂ n₂ u₂ v₂ N₂ m₂ : V.obj}

variable {X₂ W₂ T₂ E₂ f₂ j₂ k₃ f₃ μ₃ Y₃ w₃ : V.obj}
variable {Y₄ μ₄ k₄ B₄ f₄ ℓ₄ : V.obj}

/-- At the current even node T, θ is the width of the previous
    upper proposal after its move to T. -/
structure heldReply (V : ZFCModel.{0}) (D T δ H κ ρ L j₁ W₁ Z₁ θ B k f μ Y ℓ : V.obj) : Prop where
  odd : storedCut V D B k δ H κ ρ
  line : oddRecord V B k L j₁ f μ Y W₁ Z₁ ℓ
  large : Inaccessible V ℓ
  below : V.mem ℓ δ
  low : V.mem ρ μ
  saved : V.mem (V.ordered μ Y) T
  same : sharedRank V B T ℓ
  bound : V.sub ℓ θ

theorem heldReply.above (r : heldReply V D T δ H κ ρ L j₁ W₁ Z₁ θ B k f μ Y ℓ)
    (lt : V.mem θ ν) (nd : V.mem ν δ) : V.mem ℓ ν := by
  have o := r.odd.path.root.large.1.1
  rcases o.2.2 _ _ r.below (o.1 _ nd _ lt) with eq|less|bad
  · exact eq.symm ▸ lt
  · exact (ord_mem o nd).1 _ lt _ less
  exact (IU16410.not_self V _ (r.bound _ bad)).elim

theorem heldReply.next (r : heldReply V D T δ H κ ρ L j₁ W₁ Z₁ θ B k f μ Y ℓ)
    (p : upperPath V D T i δ H) (u : upperPath V D X i' δ H)
    (lt : V.mem θ ν) (nd : V.mem ν δ) (nw : V.mem ν w) (o : V.Ordinal w)
    (e : Elementary V T X E) (fix : ∀ x, V.mem x ν → V.app E x = x)
    (jump : V.sub w (V.app E ν))
    (cover : ∀ C β, sharedRank V C T β → V.mem β ν → sharedRank V C X β) :
    V.app E (V.ordered μ Y) = V.ordered μ Y ∧
    heldReply V D X δ H κ ρ L j₁ W₁ Z₁ (V.app E ν) B k f μ Y ℓ := by
  have b := r.above lt nd
  have s := cover _ _ r.same b
  have g := (ord_mem o nw).1 _ b
  obtain ⟨h,t⟩ := r.line.stationary r.odd.path p u r.same s r.large.1.1 r.below e
    (by
      intro x y
      apply fix
      rcases (V.mem_succ _ _).mp y with y|rfl
      · exact g x y
      exact b) r.saved
  exact ⟨h,r.odd,r.line,r.large,r.below,r.low,t,s,fun x y => jump _ (o.1 _ nw _ (g x y))⟩

end IU13B2.Dyadic.InternalTree.Loom
