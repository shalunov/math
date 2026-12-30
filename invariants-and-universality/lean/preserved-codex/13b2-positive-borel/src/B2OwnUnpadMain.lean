import B2OwnUnpadErdoes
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


/-- The fixed canonical Silver sentence also feeds the very same two games. -/
theorem silver_both_axes (p : IU16410.Consistent (fun V =>
    (∃ δ, Woodin V δ) ∧ silverHolds V (silverEvery sharpEMTheta))) :
    IU16410.Consistent (fun V => sameWorldBT V ∧ IU13B.ModelBT.Conclusion V) := by
  obtain ⟨V,w,s⟩ := p
  exact sharpGround.both_axes ⟨V,w,everySetIndiscernibles.ofSilver s⟩

/-- Geometry of Measure Extensions, §13.B.2, geo:card-t:main.
Consistency is existence of a membership model, with arbitrary internal omega.
The all-parameter sharp hypothesis uses the good-indiscernibles formulation.
The cardinal clauses use the stated good-set conventions. In each implication
one final model witnesses both tests and the kernel and total-map consequences. -/
theorem geo_card_t_main :
    (IU16410.Consistent (fun V => (∃ δ, Woodin V δ) ∧ everySetIndiscernibles V) →
      IU16410.Consistent (fun V => sameWorldBT V ∧ IU13B.ModelBT.Conclusion V)) ∧
    (IU16410.Consistent (fun V => ∃ δ κ,
      Woodin V δ ∧ V.mem δ κ ∧ Inaccessible V κ ∧ omegaOneGood V κ) →
      IU16410.Consistent (fun V => sameWorldBT V ∧ IU13B.ModelBT.Conclusion V)) ∧
    (IU16410.Consistent (fun V => ∃ δ κ, Woodin V δ ∧ V.mem δ κ ∧ ramseyCardinal V κ) →
      IU16410.Consistent (fun V => sameWorldBT V ∧ IU13B.ModelBT.Conclusion V)) :=
  ⟨sharpGround.both_axes,erdosGround.both_axes,ramseyGround.both_axes⟩

end IU13B2.Dyadic.InternalTree.Loom
