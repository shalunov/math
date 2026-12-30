import B2RosterCopyInternal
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


theorem stageCount.form (V : ZFCModel.{0}) (d w a : Nat) :
    relativeTicket V (fun _ s => V.mem (s a) (s d) ∧
      ∃ g, V.mem g (s d) ∧ V.Map g (s a) (s w) ∧ widthCode V (s w) (s a) g) := by
  repeat' first | apply relativeTicket.mem | apply relativeTicket.hit |
    apply relativeTicket.map | apply widthCode.ticket | apply relativeTicket.both

theorem stageCount.code :
    stageCount V D A ↔ V.mem A D ∧
      ∃ g, V.mem g D ∧ V.Map g A V.omega ∧ widthCode V V.omega A g := by
  constructor
  · rintro ⟨m,g,z,t,r⟩
    exact ⟨m,_,z,t,fun _ b => ⟨_,t.2 _ b⟩,fun _ a _ c _ _ u v =>
      r _ _ a c ((map_at t u).trans (map_at t v).symm)⟩
  rintro ⟨m,g,z,t,r⟩
  refine ⟨m,_,z,t,?_⟩
  intro x y h k l
  have u := (t.2 _ k).2
  rw [← l] at u
  exact r.2 _ h _ k _ (t.2 _ h).1 (t.2 _ h).2 u

theorem stageCount.back (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (wx : V.mem V.omega X) (d : V.mem D X) (t : V.mem A X)
    (r : stageCount V (V.app j D) (V.app j A)) : stageCount V D A := by
  have u := (innerEmbedding.ofFull e a b).read (stageCount.form V 0 1 2)
    (push D (push V.omega (V.env A))) (by rintro (_|_|n); exact d; exact wx; exact t)
  rw [stageCount.code] at r ⊢
  apply u.mpr
  change V.mem (V.app j A) (V.app j D) ∧ ∃ g, V.mem g (V.app j D) ∧
    V.Map g (V.app j A) (V.app j V.omega) ∧ widthCode V (V.app j V.omega) (V.app j A) g
  rwa [(actual_selected_omega_fixed e a b wx).1]

end IU13B2.Dyadic.InternalTree.Loom
