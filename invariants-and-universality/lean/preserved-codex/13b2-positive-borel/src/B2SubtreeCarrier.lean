import B2SubtreeValues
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


variable {g₀ : V.obj} {a₂ : localMove V δ W H κ ℓ θ R Y j Q}

/-- A legal local quotient carried into the first target. The arrows
    are the literal images of the ground graphs. The representative
    test and the two power set domains are relative to this target. -/
structure subtreeCarrier (V : ZFCModel.{0}) (A B i κ ℓ I K Z P E F L q : V.obj) : Prop where
  owns : subtreeOwner V A κ ℓ I K Z P E F
  classes : subtreeQuotient V A B i I K E F L q
  trans : V.isTrans A
  target : V.isTrans B
  arrow : Elementary V A B i
  span : NominalSpan V A B i I
  fixes : ∀ x, V.mem x κ → V.app i x = x
  jump : V.sub ℓ (V.app i κ)

theorem subtreeJump (e : Elementary V X Y i) (x : V.isTrans X) (y : V.isTrans Y)
    (a : V.mem A X) (b : V.mem a₁.T X) (z : V.mem a₁.f X) (s : subtreeLow a₁) :
    (∀ t, V.mem t (V.app i κ) → V.app (V.app i a₁.f) t = t) ∧
    V.sub (V.app i ℓ) (V.app (V.app i a₁.f) (V.app i κ)) := by
  have q := a₁.jumps s.crit
  have r := innerEmbedding.ofFull e x y
  have k := x _ a _ s.crit
  have l := x _ a _ s.width
  have m := elementary_literal_map_image e x y a b z a₁.step.1
  constructor
  · have t : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) → V.atPair (s 1) x x) := by
      apply relativeTicket.inside
      apply relativeTicket.atPair
    have g : ∀ t, V.mem t (V.app i κ) → V.atPair (V.app i a₁.f) t t :=
      (r.read t (push κ (V.env a₁.f)) (by rintro (_|n); exact k; exact z)).mp (by
        intro t p
        have v := (a₁.step.1.2 _ (a₁.before _ s.crit _ p)).2
        rwa [q.1 t p] at v)
    exact fun _ v => map_at m (g _ v)
  rw [r.entry a b z a₁.step.1 s.crit]
  exact (r.read (relativeTicket.sub V 0 1) (push ℓ (V.env (V.app a₁.f κ)))
    (by rintro (_|n); exact l; exact x _ b _ (a₁.step.1.2 _ s.crit).1)).mp q.2.1

theorem fixedSlice.transported (u : fixedSlice a₁ a₂)
    (e : Elementary V X Y i) (x : V.isTrans X) (y : V.isTrans Y)
    (h : innerGround V A) (ax : V.mem A X) (tx : V.mem a₁.T X)
    (p : V.mem a₁.f X) (q : V.mem a₂.f X)
    (v : levels V η W') (l : Inaccessible V η) (eq : Q = V.app W' η)
    (sm : V.mem ℓ η) (w : V.mem a₂.W₀ X) (z : V.mem a₂.q X) :
    subtreeCarrier V (V.app i Q) (V.app i a₂.T) (V.app i a₂.f) (V.app i κ) (V.app i ℓ)
      (V.app i a₂.I) (V.app i a₂.K) (V.app i a₂.Z) (V.app i a₂.V₀)
      (V.app i a₂.E₁) (V.app i a₂.E₂) (V.app i a₂.W₀) (V.app i a₂.q) := by
  have d := x _ ax _ u.inside
  have t : V.mem a₂.T X := u.target.symm ▸ x _ tx _ (a₁.step.1.2 _ u.inside).1
  have c := a₂.subtreeLow l v eq sm
  have g := c.realize v l eq
  have k := l.1.1.1 _ sm _ a₂.issuer.kell
  have h' := subtreeJump e x y d t q c
  exact ⟨c.owned e x y v l eq d,g.carry e x y d t q c.labels c.tuples c.unary c.binary w z,
    e.map_trans y d a₂.before,e.map_trans y t a₂.after,u.moved e x y h ax tx p q,
    c.movedSpan e x y d t q (eq.symm ▸ seedClosed.rank l v k),h'.1,h'.2⟩

end IU13B2.Dyadic.InternalTree.Loom
