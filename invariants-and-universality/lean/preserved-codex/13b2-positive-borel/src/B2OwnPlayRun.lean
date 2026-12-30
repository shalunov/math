import B2OwnPlayObserve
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

variable {rr LL₀ LL₁ D₀' D₁' x₀' y₀' nn' jj' ss' : N₀.obj}

variable (h : letterBoard V δ P S₁ S₂ d Q T E)
variable (l : closedPlan V P T E (boardStart V) G₁ A f)
variable (z₀ : boardTable V δ P S₁ S₂ d G₁ Y R)
variable (ι : Inclusion V N₀)
variable (vm : N₀.Map LL₀ (ι.j Y) (ι.j P))
variable (vt : ∀ u, N₀.mem u (ι.j Y) → N₀.atPair (ι.j R) u (N₀.app LL₀ u))
include h l z₀ vm vt

theorem boardTable.run :
    ∃ D₀ D₁ B, boardRun N₀ (ι.j P) (ι.j G₁) (ι.j Q) LL₀ D₀ D₁ B (ι.j Y) := by
  obtain ⟨D₀,D₁,B,p⟩ := boardTable.drivers h l z₀ ι vm vt
  refine ⟨_,_,B,p.play,vm,?_⟩
  intro b w
  obtain ⟨u,v,rfl⟩ := (ι.members _ _).mp w
  obtain ⟨n,x,y,M₁,J,rfl,k⟩ := (z₀.entries _).mp v
  obtain ⟨m,a,e⟩ := (ι.members _ _).mp (vm.2 _ w).1
  have q := vt _ w
  rw [←e,ι.graph] at q
  obtain ⟨r,t,g,j,i,_,_,b₀,b₁⟩ := boardTable.dual h l z₀ k a q
  have lab := boardPoint.lift ι V.empty n x y M₁ J
  rw [ι.zero] at lab
  refine ⟨_,_,_,_,_,_,_,p.observe (lift_map ι l.policy) w lab (k.lift ι)
    (i.lift ι) ?_ ((ι.mem _ _).mpr g) ?_ ?_⟩
  · rwa [←e,ι.graph]
  · rw [←e,←boardNext.lift]
    exact b₀.lift ι
  rw [←e,←boardAdjoin,←boardNext.lift]
  exact b₁.lift ι

end IU13B2.Dyadic.InternalTree.Loom
