import B2OwnRoomLinks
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

theorem widthRounds.treeOn
    (a : axisHeights V δ ξ χ H J₀ Y η) (h₀ : V.mem K η)
    (s : widthRounds V Δ Z J L₀ L₁ D₀ E₀ E₁ W₀ W₁ U U₁ Ω)
    (p : roundClock V Δ Z J)
    (x₀ : V.app L₀ V.empty = V.app H χ)
    (q : planIn V (V.app H χ) P T J₁ z G₁ K F₁ A f)
    (r : paddedMaps V Δ J L₀ L₁ D₀ E₀ E₁ R₀ R₁)
    (v : paddedTurns V Δ J D₀ E₀ E₁ R₀ P T J₁ z f A₁ B d)
    (l₀ : levelTree V ξ (sectionLevels V C₁ x y))
    (t : ∀ i, V.mem i V.omega → V.mem i Δ →
      V.mem (V.app B i) (V.app (V.app R₁ i) (V.app (sectionLevels V C₁ x y) (V.app d i)))) :
    copiedSection V (scaleRequests V) ξ (sectionLevels V C₁ x y) := by
  obtain ⟨L,D,E,W,h,l,b,g,_⟩ := s.stage p
  obtain ⟨R,y₀,e⟩ := r.combineWidth s p h.series l b g
  obtain ⟨X,o⟩ := p.markers
  obtain ⟨_,_,_,u,m⟩ := v.combineWidth s p o b g e
  refine widthLinks.treeOn a h₀ h ((l.start p).trans x₀) q y₀ u l₀ ?_
  intro n _ z
  obtain ⟨i,w,j,rfl⟩ := (o _).mp z
  rw [(m _ w j).1,(m _ w j).2,(e _ w).2]
  exact t _ w j

theorem issuedArena.noResponse (a : issuedArena G a₀ ξ)
    (h : responseData V (scaleRequests V) ξ (sectionLevels V a.X)) : False := by
  obtain ⟨f,q,l⟩ := h.respond (scaleRequests.answer V)
  obtain ⟨x,s,n⟩ := a.contest.reply f q
  exact n (sectionLevels.passes.mp (l x s))

end IU13B2.Dyadic.InternalTree.Loom
