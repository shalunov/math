import B2RebaseSeeds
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



structure lowCopy (V : ZFCModel.{0}) (A B f k ℓ I K Z P E F L q : V.obj) : Prop where
  smaller : V.mem k ℓ
  ordinal : V.Ordinal ℓ
  labels : ∀ s, V.mem s I ↔ DistinctFiniteSeed V ℓ s
  tuples : ∀ s, V.mem s K ↔ ∃ n, V.mem n V.omega ∧ V.Map s n k
  bridge : seedBridge V A B f I K Z P E F
  quotient : subtreeQuotient V A B f I K E F L q
  fixes : ∀ x, V.mem x k → V.app f x = x
  jump : V.sub ℓ (V.app f k)
  span : NominalSpan V A B f I

theorem rebase.condition (p : rebase V X Y e A) (h : chartInsert V X) (w : V.mem V.omega X)
    (r : Inaccessible V η) (v : levels V η H) (a : A = V.app H η)
    (b : V.mem B X) (u : V.mem f X) (l : V.mem I X) (t : V.mem P X)
    (z : V.mem E X) (d : V.mem F X) (j₀ : V.mem L X) (q₀ : V.mem q X)
    (m : V.mem k A) (s' : V.mem ℓ X)
    (c : lowCopy V A (V.app e B) (V.app e f) k (V.app e ℓ) (V.app e I) K Z
      (V.app e P) (V.app e E) (V.app e F) (V.app e L) (V.app e q)) :
    lowCopy V A B f k ℓ I K Z P E F L q := by
  have g := p.bridge r v a b u l t z d c.bridge
  have read := innerEmbedding.ofFull p.arrow p.source p.target
  have ko := p.source _ p.low _ m
  have oc := (read.read (relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s))
    (V.env ℓ) (fun _ => s')).mpr c.ordinal
  have k₁ := c.smaller
  have ev {x} (t₁ : V.mem x A) := p.eval u g.arrow.1 c.bridge.arrow.1 t₁
  refine ⟨(p.arrow.mem_iff ko s').mp (by rwa [p.fixed _ m]),oc,p.seeds h w s' l c.labels,
    c.tuples,g,p.quotient b u l c.bridge.small z d j₀ q₀ c.quotient,?_,?_,?_⟩
  · intro x y
    have t₁ := g.source _ m _ y
    have y₁ := (ev t₁).symm.trans ((c.fixes _ y).trans (p.fixed _ t₁).symm)
    exact p.arrow.2.1 _ _ (p.source _ b _ (g.arrow.1.2 _ t₁).1) (p.source _ p.low _ t₁) y₁
  · have s₁ := c.jump
    rw [ev m] at s₁
    exact (read.read (relativeTicket.sub V 0 1) (push ℓ (V.env (V.app f k)))
      (by rintro (_|_); exact s'; exact p.source _ b _ (g.arrow.1.2 _ m).1)).mpr s₁
  apply (subtreeRead.iff g.arrow.1).mp
  apply (read.read (subtreeRead.formula V 0 1 2 3) (push A (push B (push f (V.env I))))
    (by rintro (_|_|_|n); exact p.low; exact b; exact u; exact l)).mpr
  change subtreeRead V (V.app e A) (V.app e B) (V.app e f) (V.app e I)
  rw [p.keeps]
  exact (subtreeRead.iff c.bridge.arrow.1).mpr c.span

end IU13B2.Dyadic.InternalTree.Loom
