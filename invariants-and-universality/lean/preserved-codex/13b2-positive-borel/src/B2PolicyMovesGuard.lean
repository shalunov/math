import B2PolicyMovesWoodin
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


theorem widthGuard.narrow (h : widthGuard V Y V.omega w) (d : V.sub X Y) :
    widthGuard V X V.omega w := by
  refine ⟨h.1,?_⟩
  intro a z
  exact ⟨fun _ m => (h.2 _ z).1 _ (d _ m),fun _ p e _ q => (h.2 _ z).2 _ (d _ p) e _ (d _ q)⟩

theorem fixedSlice.chain
    {r : localMove V δ W H κ ℓ θ R Y j X}
    {t : localMove V δ W H κ ℓ θ R Y j B}
    (c : fixedSlice a₁ r) (d : fixedSlice r t) : fixedSlice a₁ t :=
  ⟨a₁.before _ c.inside _ d.inside,d.target.trans (c.acts _ d.inside),
    fun _ w => (d.acts _ w).trans (c.acts _ (r.before _ d.inside _ w)),
    d.labels.trans c.labels,d.alphabet.trans c.alphabet,d.unary.trans c.unary,d.binary.trans c.binary,
    fun _ w => ⟨(c.quotient _ (d.quotient _ w).1).1,
      (d.quotient _ w).2.trans (c.quotient _ (d.quotient _ w).1).2⟩⟩

theorem sharedOffer.guardedMove (e : Elementary V X Y j) (c : chartLists V X) (d : chartLists V Y)
    (q : V.mem Q X) (f₀ : V.mem F X) (k₀ : V.mem ℓ X)
    (t : chartLists V (V.app j Q)) (cl : omegaRosterClosed V Y)
    (a : ∀ k, V.mem k F → ∀ w, V.mem w ℓ → V.mem k w → widthGuard V X V.omega w →
      sharedOffer V X V.omega Q k w)
    (m : V.mem μ (V.app j F)) (b : V.mem w (V.app j ℓ)) (s' : V.mem μ w) (h : widthGuard V Y V.omega w) :
    sharedSeed V (V.app j Q) μ w := by
  have test : relativeTicket V (fun X s => ∀ k, V.mem k (s 0) →
      ∀ u, V.mem u (s 3) → V.mem k u → widthGuard V X (s 1) u → sharedOffer V X (s 1) (s 2) k u) := by
    repeat' first | apply sharedOffer.ticket | apply widthGuard.ticket | apply relativeTicket.inside |
      apply relativeTicket.imp | apply relativeTicket.mem
  have law : ∀ k, V.mem k (V.app j F) →
      ∀ u, V.mem u (V.app j ℓ) → V.mem k u → widthGuard V Y (V.app j V.omega) u →
      sharedOffer V Y (V.app j V.omega) (V.app j Q) k u :=
    ((innerEmbedding.ofFull e c.trans d.trans).read test
      (push F (push V.omega (push Q (V.env ℓ))))
      (by rintro (_|_|_|i); exact f₀; exact c.omega; exact q; exact k₀)).mp a
  rw [(actual_selected_omega_fixed e c.trans d.trans c.omega).1] at law
  exact (law _ m _ b s' h).seed d t (e.1.2 _ q).1 cl

end IU13B2.Dyadic.InternalTree.Loom
