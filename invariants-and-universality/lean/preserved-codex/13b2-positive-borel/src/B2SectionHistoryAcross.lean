import B2SectionHistoryStop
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


variable {C C' W₀ : V.obj}
variable (st : readingStop V B Q D R W I J k m j X Y u v₀ c e)
include st in
theorem readingStop.shared (z : V.mem C X)
    (h : ∀ Z, V.mem k m → V.atPair W k Z → V.mem (V.app c C) Z ∧ V.isTrans Z) :
    V.mem C Y ∧ V.app c C = V.app e C ∧ ∀ x, V.mem x C → V.app c x = V.app e x := by
  rcases st.across with ⟨_,rfl,_,rfl⟩|⟨km,Z,p,l⟩
  · exact ⟨z,rfl,fun _ _ => rfl⟩
  obtain ⟨a,t⟩ := h _ km p
  have r {x} (xz : V.mem x X) (b : V.mem (V.app c x) Z) :=
    l.agree st.first.lift.1 st.second.lift.1 xz b
  obtain ⟨i,b⟩ := r z a
  refine ⟨i,b,?_⟩
  intro x q
  have xt := st.first.graph.target _ z _ q
  exact (r xt (t _ a _ ((st.first.lift.mem_iff xt z).mpr q))).2

include st in
theorem readingStop.restriction (z : V.mem C X)
    (h : ∀ Z, V.mem k m → V.atPair W k Z → V.mem (V.app c C) Z ∧ V.isTrans Z)
    (g : V.mem f Y) (w : V.Map f C T') (o : V.mem T' Y)
    (r : ∀ z, V.mem z (V.app c C) → V.atPair (V.app e f) z (V.app j z)) :
    ∀ z, V.mem z C → V.app j (V.app c z) = V.app e (V.app f z) := by
  obtain ⟨a,b,p⟩ := st.shared z h
  have d := innerEmbedding.ofFull st.second.lift st.second.graph.target st.second.full
  have l : V.Map (V.app e f) (V.app e C) (V.app e T') :=
    (d.read (relativeTicket.map V 0 1 2) (push f (push C (V.env T')))
      (by rintro (_|_|n); exact g; exact a; exact o)).mp w
  intro x m
  have V₁ := r _ ((st.first.lift.mem_iff (st.first.graph.target _ z _ m) z).mpr m)
  have V₂ := st.second.lift.atPair st.second.graph.target st.second.full g (w.2 _ m).2
  rw [← p _ m] at V₂
  exact (map_at l V₁).symm.trans (map_at l V₂)

end IU13B2.Dyadic.InternalTree.Loom
