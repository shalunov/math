import B2OwnFormulaRelation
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

theorem arenaSetup.moves (r : arenaSetup a₂ D i J K F A f)
    (h : deskSpace a₂ D J Z X) (o : bit ↔ Y = V.empty) :
    ∃ R, deskArrows a₂ D f X R bit := by
  obtain ⟨R,z⟩ := V.relate X X (push V.omega (push V.empty (push D (push δ (push a₂.κ (push a₂.ρ (push (V.app a₀.H a₂.ρ) (push a₂.X (push ξ (push a₂.K (push a₂.j (push (V.app a₀.H δ) (push a₂.T (push a₂.E (push f (V.env Y))))))))))))))))
    (fun s => deskRelation V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 11) (s 12) (s 13) (s 14) (s 15) (s 16) (s 17)
      (s 0) (s 1)) (by apply deskRelation.form)
  change V.Rel X X R (fun a b => deskRelation V V.omega V.empty D δ a₂.κ a₂.ρ (V.app a₀.H a₂.ρ) a₂.X ξ a₂.K a₂.j (V.app a₀.H δ) a₂.T a₂.E f Y a b) at z
  exact ⟨_,z.1,fun a b u v => (z.2 _ _ u v).trans (deskRelation.read r h u v o)⟩

theorem issuedArena.respond (a : issuedArena G a₀ ξ) :
    responseData V (scaleRequests V) ξ (sectionLevels V a.X) := by
  obtain ⟨D,i,J,K,F,A,f,r⟩ := a.setup
  obtain ⟨Z,d⟩ := turnRoom.obtain V D V.omega_ord
  obtain ⟨X,h⟩ := r.space d
  obtain ⟨_,g⟩ := r.moves h (show False ↔ V.omega = V.empty from
    ⟨False.elim,nonempty_set V.laws.infinity.1.1⟩)
  obtain ⟨_,u⟩ := r.moves h (show True ↔ V.empty = V.empty from ⟨fun _ => rfl,fun _ => trivial⟩)
  exact h.machine r d g u

theorem issuedArena.excluded (a : issuedArena G a₀ ξ) : False :=
  a.noResponse a.respond

end IU13B2.Dyadic.InternalTree.Loom
