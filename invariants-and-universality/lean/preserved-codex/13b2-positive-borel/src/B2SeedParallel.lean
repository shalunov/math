import B2TupleTransport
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

variable {X₁ : N₀.obj}

/-- Transported generator histories reduce to ordinal comparisons.
    The two embeddings are allowed different domains and targets. -/
theorem seed_parallel (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (a : V.mem f X) (wx : V.mem V.omega X) (nw : V.mem n V.omega) (p : V.Map f n ℓ)
    (c₀ : Elementary N₀ (ι.j Y) Q₀ s₀) (tq : N₀.isTrans Q₀)
    (e₀ : Elementary N₀ X₁ Y₁ p₁) (u : N₀.sub (ι.j Y) X₁) (t₀ : N₀.isTrans X₁) (t₁ : N₀.isTrans Y₁)
    (eq : ∀ x, V.mem x ℓ → N₀.app s₀ (ι.j (V.app j x)) = N₀.app p₁ (ι.j (V.app j x))) :
    N₀.app s₀ (ι.j (V.app j f)) = N₀.app p₁ (ι.j (V.app j f)) := by
  have w := (e.1.2 _ wx).1
  rw [(actual_selected_omega_fixed e tx ty wx).1] at w
  have w' := (ι.mem _ _).mpr w
  rw [ι.natural] at w'
  obtain ⟨m,d₀⟩ := seed_transport e tx ty a wx nw p
  have q := (ι.mem _ _).mpr (e.1.2 _ a).1
  have n' := (rank_nat ι).mpr nw
  apply N₀.laws.ext
  intro z
  rw [seed_images c₀ (Rise.trans_image ι ty) tq q w' n' (lift_map ι m),
    seed_images e₀ t₀ t₁ (u _ q) (u _ w') n' (lift_map ι m)]
  apply exists_congr
  intro i
  apply and_congr_right
  intro iw
  obtain ⟨h,v,rfl⟩ := (ι.members _ _).mp iw
  rw [lift_app ι m v,d₀ _ v,eq _ (p.2 _ v).1]

end IU13B2.Dyadic.InternalTree.Loom
