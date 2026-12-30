import B2AllReadings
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

theorem denseHeight.truth (h : denseHeight M γ T a b p w α) :
    trueHeight M γ T a b p w α := by
  obtain ⟨D,r⟩ := V.cut M.carrier
    (push M.carrier (push M.edges (push (oldLabel M V.omega) (push (oldLabel M γ)
      (push (oldLabel M T) (push a (push b (push w (V.env α)))))))))
    (fun s => settlesAt V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 8) (s 9))
    (settlesAt.definable 1 2 3 4 5 6 7 0 8 9)
  change ∀ q, V.mem q D ↔ V.mem q M.carrier ∧ settles M γ T a b q w α at r
  intro S g v
  obtain ⟨q,k,e⟩ := g.ground D
  rcases e with u|u
  · exact (settles.truth M g).mpr ⟨q,k,((r _).mp u).2⟩
  obtain ⟨_,_,d,c⟩ := g.directed _ k _ v
  obtain ⟨z,l,b₀⟩ := h.read c
  exact (u _ (l.trans d) ((r z).mpr ⟨(M.valid _).mpr l.1,b₀⟩)).elim

theorem trueHeight.dense [Countable V.obj] (h : trueHeight M γ T a b p w α) :
    denseHeight M γ T a b p w α := by
  intro q x
  have l := (M.edge _ _).mp x
  obtain ⟨_,g,z⟩ := generate O l.1
  obtain ⟨_,k,d⟩ := (settles.truth M g).mp (h g (g.weaker _ z _ l))
  obtain ⟨r,_,u,v⟩ := g.directed _ z _ k
  exact ⟨r,(M.edge _ _).mpr u,d.down v⟩

theorem denseHeight.exact [Countable V.obj] :
    denseHeight M γ T a b p w α ↔ trueHeight M γ T a b p w α :=
  ⟨denseHeight.truth,trueHeight.dense⟩

def separatesRanks (M : Presentation O) (γ T a b r s w : V.obj) :=
  ∃ α β, α ≠ β ∧ trueHeight M γ T a b r w α ∧ trueHeight M γ T a b s w β

theorem separatesRanks.dense_iff [Countable V.obj] :
    separatesRanks M γ T a b r₁ r₂ w ↔
      ∃ α β, α ≠ β ∧ denseHeight M γ T a b r₁ w α ∧ denseHeight M γ T a b r₂ w β :=
  by simp only [separatesRanks,denseHeight.exact]

theorem separatesRanks.conflict [Countable V.obj]
    (h : separatesRanks M γ T a b r₁ r₂ w) (l : IU11121.Forcing.Refines O r₁ p)
    (u : IU11121.Forcing.Refines O r₂ p) (k : trueHeight M γ T a b p w α) : False := by
  obtain ⟨_,_,n,c,d⟩ := h
  exact n ((c.unique (k.below l) l.1).trans (d.unique (k.below u) u.1).symm)


end IU13B2.Dyadic.InternalTree.Loom
