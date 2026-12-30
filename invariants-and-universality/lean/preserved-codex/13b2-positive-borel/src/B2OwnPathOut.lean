import B2OwnPathLine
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

variable {M₁ M₂ J₂ x₁ y₁ X₁ X₂ O₁ O₂ R₂ : V.obj}
variable {s₁ : arenaSetup a₂ D i J K F A f}

variable {s₂ s₃ s₄ : turnState V} {b₂ b₃ b₄ : turnRecord V} {bit : Prop}

variable {a₄ : V.obj → turnState V} {b₅ : V.obj → turnRecord V}

theorem turnLine.outward (h : turnLine a₂ D i J f x y a₄ b₅)
    (w : V.mem n V.omega) (q : (b₅ n).l ≠ V.empty) :
    let b := b₅ n
    let c := b₅ b.p
    V.mem b.p n ∧ V.mem b.w b.t ∧ V.mem c.l b.l ∧
      widthStep V c.B (a₄ n).X b.B b.e b.w (fun z => V.mem z c.t) ∧
      (∀ z, V.mem z D → V.app b.k z = V.app b.e (V.app c.k z)) ∧
      V.sub (V.app b.e c.g) b.g := by
  obtain ⟨_,m⟩ := (h.action n w).mark
  rcases m with ⟨l,_⟩|⟨a,_,_,_,_,_,_,_,l,u,r,s,t,c,_⟩
  · exact (q l).elim
  rw [h.time n w] at l
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := historyRow.inj (u.symm.trans (h.oldRow w l))
  exact ⟨l,a,r,s,t,c⟩

theorem turnLine.climbs (h : turnLine a₂ D i J f x y a₄ b₅) (w : V.mem n V.omega) :
    V.mem (b₅ n).t (b₅ (V.succ n)).w :=
  (h.action n w).rise (h.action _ (V.laws.infinity.1.2 _ w))
    (h.live n w) (h.live _ (V.laws.infinity.1.2 _ w))

theorem turnLine.projects (h : turnLine a₂ D i J f x y a₄ b₅)
    (r : arenaSetup a₂ D i J K F A f) (w : V.mem n V.omega) (q : (b₅ n).l ≠ V.empty) :
    V.mem (b₅ n).g (V.app (b₅ n).k (V.app (sectionLevels V a₂.X x y) (b₅ n).l)) := by
  refine (h.action n w).read r ?_ ?_ q
  · rw [h.time _ w]; exact h.first _ w
  rw [h.time _ w]; exact h.second _ w

end IU13B2.Dyadic.InternalTree.Loom
