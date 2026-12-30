import B2SectionEdgeUp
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


variable {C C' B' N' J' K' η' μ' ω' Z₃ W₀ : V.obj}
variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
variable (st : readingStop V W₀ Q D R W I J k m j X Y u v₀ c e)
variable (n₀ : n = V.succ m)
variable (sp : localSpan V X Y (V.app D m) (V.app j (V.app D k)) c e j C B N μ ℓ J' K η b A' T' p i' F')


include sp in
theorem localSpan.relativeWidth (wx : V.mem V.omega X)
    (limit : guardLimit V X V.omega) (ol : V.Ordinal ℓ) (wg : widthGuard V Y V.omega ℓ) :
    widthGuard V T' V.omega ℓ := by
  have r := sp.record
  have t := sp.span.forward
  have s' := r.core
  have l := (sp.after _ s'.width).1
  have ww := (sp.selected.high.pull sp.span.returnMap l).close.1
  have d : relativeTicket V (fun _ s => V.Ordinal (s 0)) :=
    relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
  have o₁ := (t.read d (V.env η) (fun _ => r.cap)).mp r.height
  have y := (t.read (guardLimit.ticket V) (V.env V.omega) (fun _ => wx)).mp limit
  have g := (t.read (widthGuard.ticket V 0 1) (push V.omega (V.env η))
    (by rintro (_|n); exact wx; exact r.cap)).mp r.guard
  change guardLimit V T' (V.app i' V.omega) at y
  change widthGuard V T' (V.app i' V.omega) (V.app i' η) at g
  change V.Ordinal (V.app i' η) at o₁
  rw [t.sameOmega wx ww] at g y
  have z := (t.read (stageLevel.ticket V 0 1) (push η (V.env C))
    (by rintro (_|n); exact r.cap; exact r.cut)).mp r.rank
  change stageLevel V T' (V.app i' η) (V.app i' C) at z
  rw [sp.image] at z
  have q := (t.member (t.tx _ r.cut _ s'.critical) r.cap).mpr r.bound
  rw [sp.before _ s'.critical] at q
  have u := (t.map.2 _ r.cap).1
  refine z.reflectGuard o₁ t.ty u (y _ u o₁ g) ?_ ol (sp.selected.issuer.trans _ r.output) wg
  rcases V.ord_compare ol (ord_mem o₁ q) with b|p
  · rwa [V.laws.ext _ _ (fun x' => Iff.intro (s'.jump x') (b x'))]
  exact o₁.1 _ q _ p

end IU13B2.Dyadic.InternalTree.Loom
