import B2OwnRoomPolicy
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


variable {J₁ U₁ E₁ C₁ R₁ F₁ A₁ L₀ L₁ D₀ D₁ E₀ W₀ R₀ : V.obj}
variable {a₂ : issuedArena G a₀ ξ}

def firstRule (V : ZFCModel.{0}) (δ P d Q : V.obj) :=
  V.sub Q P ∧ V.Map d P δ ∧ ∀ m, V.mem m P → ∀ z, V.mem z δ →
    ∀ u, V.mem u P → m = V.ordered z u → V.atPair d m z

theorem firstRule.iff (t : V.isTrans P) :
    firstRule V δ P d Q ↔ V.sub Q P ∧ lengthRead V δ P d := by
  constructor
  · rintro ⟨s,m,a⟩
    exact ⟨s,m,fun _ _ h k => map_at m (a _ k _ h _ (sharp_ambient_ordered_mem_fields t k).2 rfl)⟩
  rintro ⟨s,m,a⟩
  refine ⟨s,m,?_⟩
  rintro _ p _ v _ _ rfl
  have w := (m.2 _ p).2
  rwa [a _ _ v p] at w

theorem firstRule.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun _ s => firstRule V (s 0) (s 1) (s 2) (s 3)) := by
  unfold firstRule
  repeat' first | apply relativeTicket.sub | apply relativeTicket.map | apply relativeTicket.both |
    apply relativeTicket.inside | apply relativeTicket.atPair | apply relativeTicket.imp |
    apply relativeTicket.pair

theorem arenaSetup.bounds (s : arenaSetup a₂ D i J K F A f)
    (p : upperPath V D B j δ a₀.H) :
    V.sub (V.app j a₂.Q) (V.app j (V.app a₀.H δ)) ∧
      lengthRead V δ (V.app j (V.app a₀.H δ)) (V.app j a₂.d) := by
  have z := (firstRule.iff a₂.board.tr).mpr
    ⟨(a₂.book.book.section a₂.woodin.1 V.empty).1,a₂.read⟩
  have e := innerEmbedding.ofFull p.arrow p.source p.target
  have h := (e.read (firstRule.ticket V)
    (push δ (push (V.app a₀.H δ) (push a₂.d (V.env a₂.Q))))
    (by rintro (_|_|_|n); exact p.height; exact s.plan.positions; exact s.lengths; exact s.data.reply)).mp z
  change firstRule V (V.app j δ) (V.app j (V.app a₀.H δ)) (V.app j a₂.d) (V.app j a₂.Q) at h
  rw [p.fixed] at h
  exact (firstRule.iff (s.board p).tr).mp h

end IU13B2.Dyadic.InternalTree.Loom
