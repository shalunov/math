import B2OwnPlayHistory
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


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {M₁ M₂ J₁ J₂ T₁ T₂ k₁ k₂ x₁ y₁ z₁ z₂ X₁ X₂ o₀ o₁ o₂ : V.obj}


def boardPrefix (V : ZFCModel.{0}) (o U M₂ J₂ n : V.obj) :=
  ∀ a b M₁ J, boardAt V o U n a b M₁ J → ∀ i, V.mem i n →
    ∀ m r, V.atPair M₁ i m → V.atPair J i r → V.atPair M₂ i m ∧ V.atPair J₂ i r

theorem boardPrefix.all
    (h : ∀ n, V.mem n V.omega → boardPrefix V V.empty U M₂ J₂ n →
      boardPrefix V V.empty U M₂ J₂ (V.succ n)) :
    ∀ n, V.mem n V.omega → boardPrefix V V.empty U M₂ J₂ n := by
  obtain ⟨T,t⟩ := V.cut V.omega (push V.empty (push U (push M₂ (V.env J₂))))
    (fun s => ¬ boardPrefix V (s 1) (s 2) (s 3) (s 4) (s 0))
    (by unfold boardPrefix; simp only [boardAt.parts,boardPoint.components]; sets16410)
  change ∀ n, V.mem n T ↔ V.mem n V.omega ∧ ¬ boardPrefix V V.empty U M₂ J₂ n at t
  intro n w
  by_contra no
  obtain ⟨i,k,g⟩ := V.laws.foundation _ (nonempty_set ((t _).mpr ⟨w,no⟩))
  obtain ⟨u,e⟩ := (t _).mp k
  apply e
  rcases omega_split u with rfl|⟨j,q,rfl⟩
  · exact fun _ _ _ _ _ _ l => (V.laws.empty_spec _ l).elim
  exact h _ q (Classical.byContradiction fun a => g _ (at_top _ _) ((t _).mpr ⟨q,a⟩))

end IU13B2.Dyadic.InternalTree.Loom
