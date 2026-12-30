import B2LowerRangeActual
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


variable {s₁ : returnData V} {C g₁ : V.obj}

structure supportBase (s : returnData V) (X B j Y N e C μ ℓ η : V.obj) : Prop where
  selected : selectedSupport V X B j s.K Y N e s.I ℓ
  lower : s.base C μ ℓ
  cut : V.mem C X
  target : V.mem s.B Y
  bounded : V.mem η X
  ordinal : V.Ordinal η
  guard : widthGuard V X V.omega η
  level : stageLevel V X η C
  image : V.app j C = V.app e s.B
  agrees : ∀ z, V.mem z C → V.app j z = V.app e (V.app s.f z)

theorem supportBase.before (r : supportBase s₁ X B j Y N e C μ ℓ η)
    (d : comparedSpan V X B j s₁.K s₁.I e A T p i g₁)
    (m : V.mem x s₁.B) : V.mem (V.app e x) A := by
  have u := r.selected
  have a := innerEmbedding.ofFull u.image u.issuer.trans u.target
  have t := u.issuer.trans
  have b := r.lower.bridge
  rcases r.lower.span _ m with ⟨z,n,h⟩|⟨f,l,f₀,l₀,q,y,v⟩
  · rw [← h,← r.agrees _ n,← d.arrows _ (u.source.trans _ r.cut _ n)]
    exact (d.low.2 _ (d.forward.map.2 _ (u.source.trans _ r.cut _ n)).1).1
  have g := t _ r.target _ (b.arrow.1.2 _ f₀).1
  have h := t _ r.target _ q
  have eq := (a.readPair g h (t _ r.target _ m)).mpr y
  have law : relativeTicket V (fun _ s =>
      ∀ t z, V.atPair (s 0) t z → t = s 1 → z = s 2) := by
    repeat' first | apply relativeTicket.eachEdge | apply relativeTicket.imp | apply relativeTicket.eq
  have z : ∀ t z, V.atPair (V.app e (V.app s₁.f f)) t z → t = V.app e l → z = V.app e x :=
    (a.read law (push (V.app s₁.f f) (push l (V.env x)))
      (by rintro (_|_|n); exact g; exact h; exact t _ r.target _ m)).mp (by rintro _ _ w rfl; exact v _ w)
  rw [← r.agrees _ f₀] at eq z
  exact (d.contains (u.source.trans _ r.cut _ f₀) l₀ eq (fun _ w => z _ _ w rfl)).1

end IU13B2.Dyadic.InternalTree.Loom
