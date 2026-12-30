import B2MarkedBankOffer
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


theorem localMove.savedBelow
    (r : localMove V δ H Z κ ℓ θ R Y j (V.app H η))
    (a : Inaccessible V η) (b : V.mem η δ) (k : V.mem κ η)
    (bound : V.sub Z (V.app H δ)) (t : V.mem i κ)
    (mark : ∀ x, V.atPair Z i x ↔ V.mem x P)
    (u : V.mem U (V.app H η)) (sm₀ : V.sub P (V.app H δ))
    (below : ∀ χ z, V.mem χ κ → V.atPair P χ z → V.atPair U c z)
    (cc : V.mem c G.C)
    (l : V.mem ν ℓ) (hℓ : Inaccessible V ℓ)
    (x₀ : V.mem (V.ordered ν z) (V.app H ℓ)) (hit : V.atPair P ν z) :
    V.atPair (V.app r.f U) c z := by
  have g := r.issuer
  have v := g.v
  have h := g.h
  have o := h.1.1
  have sm := v.mono o (at_top _ _) b _ u
  have a₁ : Inaccessible V κ := r.issue.inaccessible
  obtain ⟨W₀,h₀⟩ := v.restrict o g.kδ
  have ck := h₀.trans a₁.1.1 (at_top _ _) _ (column_codes G a₁ h₀) _ cc
  rw [← v.agree h₀ o (below_top g.kδ) (at_top _ _)] at ck
  obtain ⟨d,e⟩ := r.separateFix b k _ ck
  obtain ⟨_,kx,jump,_⟩ := issuer_bounded g bound
  have tr := g.r.trans g.θo (at_top _ _)
  have ia := (issuer_tagged g bound sm₀ t mark x₀).mp hit
  have kt := g.θo.1 _ g.δθ _ g.kδ
  have tc := ck
  rw [← g.r.agree v g.θo (below_top g.δθ) (below_top g.kδ)] at tc
  have idc := rankPointFixed g.r g.θo a₁ kt g.el g.ty g.fixed _ tc
  have high := testBelow_move g.el tr g.ty (issuer_under_top g sm₀) kx (issuer_below g _ sm)
    (g.r.mono g.θo (at_top _ _) kt _ tc) below (jump _ l) ia
  rw [idc] at high
  have ks := inaccessible_no_last_rank a _ k
  have sub := v.trans o (at_top _ _) _ sm
  obtain ⟨C,w,_,q,g₁⟩ := r.box a b ks (at_top _ _) hℓ sub
  have e₁ := g₁ _ _ (v.mono o (below_top (o.1 _ b _ ks)) (at_top _ _) _ ck)
    (sharp_ambient_ordered_mem_fields (v.trans o (below_top g.ellδ)) x₀).2
  rw [d,e] at e₁
  exact (r.step.sub_iff r.before r.after w u).mpr q _ (e₁.mpr high)

end IU13B2.Dyadic.InternalTree.Loom
