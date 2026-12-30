import B2OwnFormulaRead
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

def deskEdge (V : ZFCModel.{0}) (o z D δ κ ρ H T ξ K I P L A f Y a b : V.obj)
    (s t : turnState V) (h : turnRecord V) :=
  ∃ c d r u v, deskStateCode V z s.X s.j s.θ s.n s.x s.y s.M s.J s.R c ∧
    deskStateCode V z t.X t.j t.θ t.n t.x t.y t.M t.J t.R d ∧
    deskRow V h.B h.k h.g h.t h.l r ∧ deskRow V h.p h.e h.E h.w r u ∧
    a = V.ordered c v ∧ b = V.ordered d u ∧ (V.mem s.n t.x ↔ Y = z) ∧
    deskLink V o z D δ κ ρ H T ξ K I P L A f s t h

theorem deskEdge.form (V : ZFCModel.{0}) (o z D δ κ ρ H T ξ K I P L A f Y a b
    X j θ n x y M J R X' j' θ' n' x' y' M' J' R' p e E w t B k g l : Nat) :
    V.D (fun s => deskEdge V (s o) (s z) (s D) (s δ) (s κ) (s ρ) (s H) (s T) (s ξ) (s K) (s I) (s P) (s L) (s A) (s f) (s Y) (s a) (s b)
      (turnState.mk (s X) (s j) (s θ) (s n) (s x) (s y) (s M) (s J) (s R))
      (turnState.mk (s X') (s j') (s θ') (s n') (s x') (s y') (s M') (s J') (s R'))
      (turnRecord.mk (s p) (s e) (s E) (s w) (s t) (s B) (s k) (s g) (s l))) := by
  unfold deskEdge
  repeat' first | apply deskStateCode.form | apply deskRow.form | apply deskLink.form | apply ZFCModel.D.atom | apply ZFCModel.D.equal | apply ZFCModel.D.orderedEq | apply ZFCModel.D.both | apply ZFCModel.D.iff | apply ZFCModel.D.some

theorem deskEdge.read :
    deskEdge V V.omega V.empty D δ a₂.κ a₂.ρ (V.app a₀.H a₂.ρ) a₂.X ξ a₂.K a₂.j (V.app a₀.H δ) a₂.T a₂.E f Y a b s₂ s₃ b₂ ↔
    (∃ v, a = V.ordered s₂.code v) ∧ b = V.ordered s₃.code b₂.code ∧
    (V.mem s₂.n s₃.x ↔ Y = V.empty) ∧ deskLink V V.omega V.empty D δ a₂.κ a₂.ρ (V.app a₀.H a₂.ρ) a₂.X ξ a₂.K a₂.j (V.app a₀.H δ) a₂.T a₂.E f s₂ s₃ b₂ := by
  unfold deskEdge
  simp only [deskStateCode.read,deskRow.read]
  constructor
  · rintro ⟨_,_,_,_,v,rfl,rfl,rfl,rfl,h,d,s⟩
    exact ⟨⟨_,h⟩,d,s⟩
  rintro ⟨⟨_,h⟩,d,s⟩
  exact ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,h,d,s⟩

end IU13B2.Dyadic.InternalTree.Loom
