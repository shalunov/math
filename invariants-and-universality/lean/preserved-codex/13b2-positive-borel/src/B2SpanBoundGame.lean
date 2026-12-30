import B2SpanBoundIssuers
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


variable {ω₁ J₁ U₁ E₁ y₁ b₁ o₁ : V.obj}
variable {C₁ O₁ R₁ F₁ E₂ A₁ M₁ V₁ Y₂ : V.obj}

theorem internalLinks.signed
    (p : axisPacket (levyPresentation V δ) Q' π κ γ ξ T' U' A' Y')
    (a : axisHeights V δ ξ χ H J₀ Y η) (h₀ : V.mem K η)
    (s : internalLinks V L D E W U U₁) (x₀ : V.app L V.empty = V.app H χ)
    (q : planIn V (V.app H χ) P T J₁ z G₁ K F₁ A f)
    (r : rootRoutes V L D E R)
    (v : localTurns V D E R P T J₁ z f X A₁ B d)
    (xr : V.mem x (C V)) (yr : V.mem y (C V)) (b₀ : C₁ = A' ∨ C₁ = Y')
    (t : ∀ n, V.mem n V.omega → V.mem n X →
      V.mem (V.app B n) (V.app (V.app R n) (V.app (sectionLevels V C₁ x y) (V.app d n)))) :
    copiedSection V (scaleRequests V) ξ (sectionLevels V C₁ x y) ∧
      ((C₁ = A' ∧ V.atPair Q' x y) ∨ (C₁ = Y' ∧ ¬ V.atPair Q' x y)) := by
  obtain ⟨I,J,F,u,c⟩ := s.series.realize
  rw [← x₀] at q
  obtain ⟨h,g⟩ := v.mount s.series r u c q
  obtain ⟨_,w⟩ := v.words
  refine h.localPayoff p a x₀ h₀ (s.nodes c) xr yr b₀ (markedWords.fromMap v.lengths w ?_ ?_) ?_
  · intro n i j
    have l : levelTree V ξ (sectionLevels V C₁ x y) := by
      rcases b₀ with rfl|rfl
      · exact (p.ground.sections x y).1
      exact (p.ground.sections x y).2
    obtain ⟨_,_,_,_,_,m⟩ := a.room.words a.target l
    have y₀ := (m _ (v.lengths.2 _ i).1).2
    have b := a.size.1.1
    have z₁ := b.1 _ a.high _ a.room.lower
    rw [← a.levelsOk.agree a.room.rank.levelsOk b (below_top a.high) (below_top a.room.lower)] at y₀
    have y₁ := a.levelsOk.mono b (at_top _ _) z₁ _ y₀
    rw [← x₀] at y₁
    exact u.diagram.ranks _ i _ ((r.2.1 _ i).1.2 _ y₁).1 _ (t _ i j)
  · intro k n j _ nw g p
    obtain ⟨rfl,rfl⟩ := (c _ _ _ nw).mp ⟨g,p⟩
    exact v.extend _ nw
  intro n j nw w z
  rw [← g _ _ nw w]
  exact t _ nw z

end IU13B2.Dyadic.InternalTree.Loom
