import B2SegmentCopySupply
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


structure sharedSeed (V : ZFCModel.{0}) (Q k w : V.obj) : Prop where
  issued : ∃ X T i I K Z P E F W q, subtreeCarrier V Q T i k w I K Z P E F W q ∧
    sharedRank V Q T w ∧ omegaRosterClosed V T ∧ seedReading V i I E ∧
    seedReading V i P F ∧ V.sub I (V.app i K) ∧ returnSlice V X Q k w T i I K E F W q

theorem sharedOffer.seed (s₁ : sharedOffer V X V.omega Q k w)
    (c : chartLists V X) (t : chartLists V Q) (q : V.mem Q X)
    (o : omegaRosterClosed V X) : sharedSeed V Q k w := by
  obtain ⟨T,m,tt,s',c',i,_,h,fix,⟨z,e,p⟩,I,_,K,_,Z,_,P,_,E,_,F,_,W,_,l,_,st,
    cls,sp,u,y,r,D,g,b⟩ := s₁
  have a := h.sound c q m
  rw [← map_at a.1 g] at b
  rw [← map_at a.1 e] at p
  have arm : subtreeCarrier V Q T i k w I K Z P E F W l :=
    ⟨st.read t,cls,t.trans,tt,a,(subtreeRead.iff a.1).mp sp,fun _ x => map_at a.1 (fix _ x),p⟩
  exact ⟨X,T,i,I,K,Z,P,E,F,W,l,arm,s',o.part c.trans m c',y,r,b,u⟩

theorem sharedOffer.move (e : Elementary V X Y j) (c : chartLists V X) (d : chartLists V Y)
    (q : V.mem Q X) (f₀ : V.mem F X) (k₀ : V.mem ℓ X)
    (t : chartLists V (V.app j Q)) (cl : omegaRosterClosed V Y)
    (a : ∀ k, V.mem k F → ∀ w, V.mem w ℓ → V.mem k w → widthGuard V X V.omega w →
      sharedOffer V X V.omega Q k w)
    (m : V.mem μ (V.app j F)) (b : V.mem w (V.app j ℓ)) (s' : V.mem μ w) (h : Inaccessible V w) :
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
  exact (law _ m _ b s' (widthGuard.down h Y)).seed d t (e.1.2 _ q).1 cl

end IU13B2.Dyadic.InternalTree.Loom
