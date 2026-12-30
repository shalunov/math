import B2ElasticStore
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


theorem descentBook.readBend
    (h : descentBook G a₀ X ξ τ W A j B K L Q)
    (l : Inaccessible V δ) (oj : V.Ordinal j)
    (p : playBase G δ (V.ordered X w) τ W A)
    (sym : fullSymbol G c) (q₀ : bendSymbol G q)
    (m₀ : V.Map z V.omega (V.app a₀.H μ)) (args : bendArgs V z c) (at₀ : V.atPair Y q z)
    (r : V.atPair L (V.ordered f (V.ordered μ Y)) α) :
    playBase G δ (V.ordered X f) τ W A ∧ V.mem τ α ∧ V.Ordinal α ∧
      ∃ H, levels V (plusThree V α) H ∧ V.sub (V.app a₀.H δ) (V.app H (plusThree V α)) ∧
        bendsAt V (V.app H (plusThree V α)) (sharpTag V) α (V.ordered X f) δ μ V.omega c ∧
        ∀ y, V.Map y V.omega (V.app a₀.H μ) →
          (V.atPair Y c y ↔ rawNext V (V.app H (plusThree V α)) (sharpTag V) α (V.ordered X f) δ y) := by
  obtain ⟨t,ta,rf⟩ := h.replyLevel r
  have a := ord_mem (ordinal_succ_native oj) t
  have b : playBase G δ (V.ordered X f) τ W A :=
    ⟨p.rank,p.stages,p.large,rf.pushed a₀.levelsOk at₀,p.stock⟩
  obtain ⟨_,_,_,s,g,_⟩ := rf.values b l a₀.levelsOk (plusThree.ordinal a)
    (below_top (below_top (at_top _ _))) ta
  obtain ⟨H₁,v,rfl⟩ := s.localRank
  obtain ⟨_,fr⟩ := s.truth
  obtain ⟨_,diag,_⟩ := b.expose l a₀.levelsOk s
  have e := diag.contains _ (a₀.levelsOk.ordinals l.1.1 (at_top _ _) _
    (l.1.1.1 _ l.2.1 _ V.laws.infinity.1.1))
  have tr := v.trans s.height (at_top _ _)
  exact ⟨b,ta,a,H₁,v,diag.contains,(q₀.2 fr tr e g m₀ args).mp at₀,fun _ y => sym.2 fr tr e g y⟩

end IU13B2.Dyadic.InternalTree.Loom
