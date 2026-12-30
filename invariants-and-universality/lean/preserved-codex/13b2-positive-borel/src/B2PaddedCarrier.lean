import B2PaddedSigned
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


theorem localMove.ownedCarrier (r : localMove V δ W H κ ℓ θ R Y j A)
    (h : Inaccessible V σ) (v : levels V σ H') (e : A = V.app H' σ) (l : V.mem ℓ σ) :
    subtreeCarrier V A r.T r.f κ ℓ r.I r.K r.Z r.V₀ r.E₁ r.E₂ r.W₀ r.q := by
  subst A
  have c := chartBase.rank h v
  have u := r.subtreeLow h v rfl l
  have b := (u.stock h v rfl).read ⟨r.before,c.omega,c.insert,c.ranges⟩
  have k := seedClosed.rank h v (h.1.1.1 _ l _ r.issuer.kell)
  have m := r.jumps u.crit
  exact ⟨b,u.realize v h rfl,r.before,r.after,r.step,
    (r.issue.literalSpan r.before r.after r.step.1 k).2.2.1,m.1,m.2.1⟩

variable {a₂ : localMove V δ W H κ ℓ θ R Y j Q}

theorem fixedSlice.issuedCut (s : fixedSlice a₁ a₂)
    (h : Inaccessible V σ) (v : levels V σ H') (e : A = V.app H' σ)
    (o : Inaccessible V η) (u : levels V η W') (q : Q = V.app W' η)
    (m : V.mem κ η) :
    returnCut V Q κ ℓ a₁.f a₁.I a₁.K a₁.E₁ a₁.E₂ a₁.W₀ a₁.q a₂.T a₂.f a₂.W₀ a₂.q := by
  subst Q A
  have k := tuplesLow u o m (fun x => (a₂.edge.tuples x).mp)
  have t := a₂.returnQuotient h v rfl s.inside k (returnClosed.rank o u k _)
  have j := a₂.jumps (u.ordinals o.1.1 (at_top _ _) _ m)
  have a := (a₂.issue.literalSpan a₂.before a₂.after a₂.step.1 (seedClosed.rank o u m)).2.2.1
  change NominalSpan V _ _ _ a₂.I at a
  rw [s.labels,s.alphabet,s.unary,s.binary] at t
  rw [s.labels] at a
  exact ⟨a₂.before,a₂.after,a₂.step,s.target,s.acts,j.1,j.2.1,a,t,
    fun _ x => (s.quotient _ x).1,fun _ x => (s.quotient _ x).2⟩

end IU13B2.Dyadic.InternalTree.Loom
