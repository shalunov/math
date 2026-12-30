import B2AnchorChoice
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



theorem earlierGraphs.shiftSeeds (p : earlierGraphs V A D P)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (a : V.mem A X) (q : V.mem Q X) (f : V.mem F X) (s : V.mem ℓ X) (z : V.mem P X)
    (h : Inaccessible V η) (v : levels V η W) (x : A = V.app W η)
    (b : Inaccessible V ν) (g : levels V ν H) (y : Q = V.app H ν)
    (m : V.mem μ (V.app j F)) (o : V.mem V.omega μ) (b₀ : V.Ordinal μ)
    (u : ∀ k, V.mem k F → ∀ w, V.mem w ℓ → V.mem k w → seedOffer V X V.omega Q k w P) :
    ∀ w, V.mem w (V.app j ℓ) → V.mem μ w → seedSystem V (V.app j Q) μ w := by
  subst A Q
  have r := innerEmbedding.ofFull e tx ty
  have w := tx _ q _ (rank_omega_mem b g)
  have test : relativeTicket V (fun X s => ∀ k, V.mem k (s 0) →
      ∀ u, V.mem u (s 3) → V.mem k u → seedOffer V X (s 1) (s 2) k u (s 4)) := by
    apply relativeTicket.inside
    apply relativeTicket.inside
    apply relativeTicket.imp
    · apply relativeTicket.mem
    apply seedOffer.ticket
  have law : ∀ t, V.mem t (V.app j ℓ) → V.mem μ t →
      seedOffer V Y (V.app j V.omega) (V.app j (V.app H ν)) μ t (V.app j P) :=
    (r.read test (push F (push V.omega (push (V.app H ν) (push ℓ (V.env P)))))
      (by rintro (_|_|_|_|i); exact f; exact w; exact q; exact s; exact z)).mp u _ m
  rw [(actual_selected_omega_fixed e tx ty w).1] at law
  have ta := v.trans h.1.1 (at_top _ _)
  have tq := g.trans b.1.1 (at_top _ _)
  obtain ⟨_,t,_⟩ := fixedRestrict e tx ty a
  obtain ⟨_,t',_⟩ := fixedRestrict e tx ty q
  exact fun w' r' s' => (law _ r' s').system o b₀ (innerGround.image h v t (r.transitive a ta))
    ((chartBase.rank b g).lists tq (r.transitive q tq) t') (fun _ _ w => p.moved r a z w ta)


end IU13B2.Dyadic.InternalTree.Loom
