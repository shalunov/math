import B2TraceTypeRead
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


theorem testBelow_move
    (e₀ : IU13B1.Large.Elementary V X Y j) (t₀ : V.isTrans X) (t₁ : V.isTrans Y)
    (px : V.mem P X) (kx : V.mem κ X) (ux : V.mem U X) (cx : V.mem c X)
    (p₀ : ∀ ν z, V.mem ν κ → V.atPair P ν z → V.atPair U c z)
    (b₀ : V.mem ν (V.app j κ)) (m : V.atPair (V.app j P) ν z) :
    V.atPair (V.app j U) (V.app j c) z := by
  have f : relativeTicket V (fun X s => ∀ ν, V.mem ν (s 0) → ∀ z, V.mem z X →
      V.atPair (s 1) ν z → V.atPair (s 2) (s 3) z) := by
    apply relativeTicket.inside
    apply relativeTicket.each
    apply relativeTicket.imp
    · apply relativeTicket.atPair
    apply relativeTicket.atPair
  let y := push κ (push P (push U (V.env c)))
  have ok : ∀ i, V.mem (y i) X := by
    rintro (_|_|_|i)
    · exact kx
    · exact px
    · exact ux
    exact cx
  have h : ∀ ν, V.mem ν (V.app j κ) → ∀ z, V.mem z Y →
      V.atPair (V.app j P) ν z → V.atPair (V.app j U) (V.app j c) z :=
    (f.move (s:=y) e₀ t₀ t₁ 4 cx (fun i _ => ok i)).mp (fun ν h z _ => p₀ _ _ h)
  exact h _ b₀ _ (sharp_ambient_ordered_mem_fields t₁ (t₁ _ (e₀.1.2 _ px).1 _ m)).2 m

theorem enduringTests.lift
    (p : enduringTests V δ H B T X c P)
    (g : NominalIssuer V δ H Z κ ℓ θ A R Y j)
    (bound : V.sub Z (V.app H δ)) (t : V.mem i κ)
    (mark : ∀ x, V.atPair Z i x ↔ V.mem x P)
    (u : V.mem U (V.app H δ)) (m : namedClipping G H δ X B T κ U)
    (cc : V.mem c G.C) (h : Inaccessible V κ)
    (l : V.mem ν ℓ) (a : V.mem (V.ordered ν z) (V.app H ℓ)) (hit : V.atPair P ν z) :
    V.atPair (V.app j U) c z := by
  obtain ⟨_,kx,k,_⟩ := issuer_bounded g bound
  have tr := g.r.trans g.θo (at_top _ _)
  have r := (issuer_tagged g bound p.1 t mark a).mp hit
  obtain ⟨H₁,v₁⟩ := g.v.restrict g.h.1.1 g.kδ
  have c₀ := v₁.trans h.1.1 (at_top _ _) _ (column_codes G h v₁) _ cc
  have kt := g.θo.1 _ g.δθ _ g.kδ
  rw [← g.r.agree v₁ g.θo (below_top kt) (at_top _ _)] at c₀
  have e := rankPointFixed g.r g.θo h kt g.el g.ty g.fixed _ c₀
  have y := testBelow_move g.el tr g.ty (issuer_under_top g p.1) kx (issuer_below g _ u)
    (g.r.mono g.θo (at_top _ _) kt _ c₀)
    (fun _ _ d b => p.below g.v g.h.1.1 m g.kδ cc d b) (k _ l) r
  rwa [e] at y

end IU13B2.Dyadic.InternalTree.Loom
