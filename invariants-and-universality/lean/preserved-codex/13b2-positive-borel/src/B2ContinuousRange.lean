import B2SectionEdgeActual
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


theorem chartCount.rangeOfMap (m : V.Map f X Y) (c : Count V X) :
    ∃ G₁, Count V G₁ ∧ ∀ x, V.mem x X → V.mem (V.app f x) G₁ := by
  obtain ⟨D,d⟩ := V.cut Y (push X (V.env f))
    (fun s => ∃ x, V.mem x (s 1) ∧ V.atPair (s 2) x (s 0)) (by sets16410)
  change ∀ y, V.mem y D ↔ V.mem y Y ∧ ∃ x, V.mem x X ∧ V.atPair f x y at d
  obtain ⟨R,u⟩ := V.relate D X (V.env f)
    (fun s => V.atPair (s 2) (s 1) (s 0)) (by sets16410)
  change V.Rel D X R (fun y x => V.atPair f x y) at u
  obtain ⟨g,t,r⟩ := select u (fun _ a => ((d _).mp a).2)
  refine ⟨D,ZFCModel.trans (show V.AtMost D X from ⟨g,t,?_⟩) c,
    fun _ a => (d _).mpr ⟨(m.2 _ a).1,_,a,(m.2 _ a).2⟩⟩
  intro x y a b e
  exact (map_at m (r x a)).symm.trans ((congrArg (V.app f) e).trans (map_at m (r y b)))

theorem ordinal_in_shifted_rank (h : Inaccessible V κ)
    (v : levels V κ H) (x : X = V.app H κ)
    (a : V.isTrans Y) (e : IU13B1.Large.Elementary V X Y j)
    (m : V.mem β κ) (o : V.Ordinal z) (y : V.mem z (V.app j (V.app H β))) :
    V.mem z (V.app j β) := by
  subst X
  have r : relativeTicket V (fun _ s => ∀ z, V.mem z (s 0) → V.Ordinal z → V.mem z (s 1)) := by
    apply relativeTicket.inside
    apply relativeTicket.imp
    · exact relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
    exact relativeTicket.mem V 0 2
  have q := (innerEmbedding.ofFull e (v.trans h.1.1 (at_top _ _)) a).read r
    (push (V.app H β) (V.env β)) (by
      rintro (_|n)
      · exact column_level v m
      exact v.ordinals h.1.1 (at_top _ _) _ m)
  exact q.mp (fun _ s t => ordinal_in_actual_rank h.1.1 v (below_top m) t s) _ y o

end IU13B2.Dyadic.InternalTree.Loom
