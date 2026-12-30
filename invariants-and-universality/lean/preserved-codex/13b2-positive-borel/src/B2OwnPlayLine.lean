import B2OwnPlayRun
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


def boardAt (V : ZFCModel.{0}) (o U n x y M₁ J : V.obj) :=
  V.atPair U n (boardPoint V o n x y M₁ J)

theorem boardAt.parts : boardAt V a U n x y M₁ J ↔
    ∃ t, V.atPair U n t ∧ t = boardPoint V a n x y M₁ J :=
  ⟨fun w => ⟨_,w,rfl⟩,by rintro ⟨_,w,rfl⟩; exact w⟩

theorem boardAt.unique (u : V.Map U V.omega Y)
    (p : boardAt V a U n x y M₁ J) (q : boardAt V a U n x₁ y₁ M₂ J₂) :
    x = x₁ ∧ y = y₁ ∧ M₁ = M₂ ∧ J = J₂ :=
  (boardPoint.inj ((map_at u p).symm.trans (map_at u q))).2.2

def boardLine (V : ZFCModel.{0}) (o U x y n : V.obj) :=
  ∃ a b M₁ J, boardAt V o U n a b M₁ J ∧ MatchesWord V a x n ∧ MatchesWord V b y n

theorem boardLine.all (g : gamePath V Y (boardStart V) D₀ D₁ y U)
    (p : ∀ n, V.mem n V.omega → boardLine V V.empty U x y n →
      boardLine V V.empty U x y (V.succ n)) :
    ∀ n, V.mem n V.omega → boardLine V V.empty U x y n := by
  obtain ⟨T,h⟩ := V.cut V.omega (push V.empty (push U (push x (V.env y))))
    (fun s => ¬boardLine V (s 1) (s 2) (s 3) (s 4) (s 0))
    (by unfold boardLine; simp only [boardAt.parts,boardPoint.components,MatchesWord]; sets16410)
  change ∀ i, V.mem i T ↔ V.mem i V.omega ∧ ¬boardLine V V.empty U x y i at h
  intro n w
  by_contra bad
  obtain ⟨i,u,a⟩ := V.laws.foundation _ (nonempty_set ((h _).mpr ⟨w,bad⟩))
  obtain ⟨iw,l⟩ := (h _).mp u
  apply l
  rcases omega_split iw with rfl|⟨k,q,rfl⟩
  · exact ⟨_,_,_,_,g.2.1,fun _ t => (V.laws.empty_spec _ t).elim,
      fun _ t => (V.laws.empty_spec _ t).elim⟩
  exact p _ q (Classical.byContradiction fun no => a _ (at_top _ _) ((h _).mpr ⟨q,no⟩))

end IU13B2.Dyadic.InternalTree.Loom
