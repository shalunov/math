import B2OwnGroundWorld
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


/-- The arbitrary-parameter indiscernibles formulation of the printed
ground theory. A bounded predicate is named in full. Other parameters
are marked by the membership relation and a distinguished point. -/
def sharpGround (V : ZFCModel.{0}) :=
  (∃ δ, Woodin V δ) ∧ everySetIndiscernibles V

theorem sharpGround.forced (p : IU16410.Consistent sharpGround) :
    IU16410.Consistent signedConclusion := by
  obtain ⟨W,u,v⟩ := p
  have := Cross.small_hull W
  obtain ⟨ε,w⟩ := countable_woodin u
  exact ((v.elementary (Cross.hullMap W)).columns.actual w).consistent

theorem sharpGround.both_axes (p : IU16410.Consistent sharpGround) :
    IU16410.Consistent (fun V => sameWorldBT V ∧ IU13B.ModelBT.Conclusion V) :=
  signedConclusion.both (sharpGround.forced p)

/-- Right-hand good-set formulation of Gitman–Welch 6.3, with the
inaccessibility of the rank cut displayed separately. -/
def ramseyGoodGround (V : ZFCModel.{0}) :=
  ∃ δ κ, Woodin V δ ∧ V.mem δ κ ∧ Inaccessible V κ ∧ sizeKappaGood V κ

theorem ramseyGoodGround.forced (p : IU16410.Consistent ramseyGoodGround) :
    IU16410.Consistent signedConclusion := by
  obtain ⟨_,_,_,w,d,a,u⟩ := p
  obtain ⟨_,_,_,_,_,r⟩ := u.span_run w d a
  exact r.consistent

theorem ramseyGoodGround.both_axes (p : IU16410.Consistent ramseyGoodGround) :
    IU16410.Consistent (fun V => sameWorldBT V ∧ IU13B.ModelBT.Conclusion V) :=
  signedConclusion.both (ramseyGoodGround.forced p)

end IU13B2.Dyadic.InternalTree.Loom
