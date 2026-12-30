import B2OwnMenuInitial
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
variable {MM : a₀.ext.obj}

theorem firstBook.clock (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q) :
    V.Ordinal j ∧ V.mem τ j := by
  obtain ⟨o,_,u,_⟩ := h.arena.large.matching
  exact ⟨o,o.1 _ u _ h.arena.small⟩

theorem firstBook.shrinkEntry
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (t : responseLedger a₀ d Q RR PP II JJ)
    (s : tableState a₀ ξ B j K L yy II JJ KK LL)
    (w : wordAt a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy) ii ww)
    (u : a₀.ext.mem nn a₀.ext.omega) (z : a₀.ext.mem bb (a₀.emb.j (V.succ j)))
    (r : a₀.ext.atPair KK (a₀.ext.ordered ww (a₀.ext.app a₀.F (a₀.ext.app II nn))) bb) :
    ∃ β, a₀.ext.mem β bb ∧ a₀.ext.mem β (a₀.emb.j (V.succ j)) ∧
      a₀.ext.atPair LL (a₀.ext.ordered ww nn) β := by
  have hit := ((sectionLevels.read _ _ _ _).2 _ w.1 _).mp w.2.1
  obtain ⟨n,_,_,f,s₁⟩ := entryBack.make w.1 w.2.2 hit
  obtain ⟨m,R,_,_,e,g,q⟩ := t.old u
  have eq := s₁.2.2.2.2.2.1
  subst ww
  obtain ⟨α,_,rfl⟩ := (a₀.emb.members _ _).mp z
  obtain ⟨v,_,_,a,b₁⟩ := (s.up _ _ _).mp r
  rw [← e,← a₀.emb.ordered,columnInclusion] at a
  obtain ⟨β,c,_,d₁,_⟩ := h.book.lower h.clock.1 (h.rows l d₀ s₁).1 l.1 a q
  have y := (a₀.emb.mem _ _).mpr ((h.book.reply _ _ _).mp d₁).2.2.1
  refine ⟨_,(a₀.emb.mem _ _).mpr c,y,(s.down _ _ _).mpr ⟨v,u,y,b₁,?_⟩⟩
  rw [← g,← a₀.emb.ordered,columnInclusion]
  exact d₁

end IU13B2.Dyadic.InternalTree.Loom
