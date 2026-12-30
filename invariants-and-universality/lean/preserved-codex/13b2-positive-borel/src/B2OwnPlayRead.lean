import B2OwnPlayStep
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


theorem inkStep.carry (i : inkStep V n a b) (m : MatchesWord V a x n)
    (w : V.mem n b ↔ V.mem n x) : MatchesWord V b x (V.succ n) := by
  intro j u
  rcases (V.mem_succ _ _).mp u with v|rfl
  · exact (i.1 _ v).symm.trans (m _ v)
  exact w

theorem boardRun.lines (p₀ : boardRun V P G₁ Q L D₀ D₁ B Y)
    (g₀ : gamePath V Y (boardStart V) D₀ D₁ y U) (o : playRead V false U B x) :
    ∀ n, V.mem n V.omega → boardLine V V.empty U x y n := by
  apply boardLine.all g₀
  rintro n w ⟨a,b,M₁,J,l,q,s⟩
  obtain ⟨r,c,h⟩ := p₀.current g₀ w l
  obtain ⟨b',t,i,j⟩ := p₀.progress g₀ w h
  refine ⟨_,_,_,_,t,h.first.carry q ?_,i.carry s j⟩
  rw [o _ w,←h.light]
  constructor
  · exact fun u => ⟨_,_,rfl,(g₀.1.2 _ w).2,u⟩
  rintro ⟨i₀,d,e,k,v⟩
  change i₀ = n at e
  subst i₀
  rwa [map_at g₀.1 k]

end IU13B2.Dyadic.InternalTree.Loom
