import B2OwnPlayTrack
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


theorem letterBoard.challenge
    (u : letterBoard V δ (V.app a₀.H δ) S₁ S₂ d Q T E)
    (v : closedPlan V (V.app a₀.H δ) T E (boardStart V) G₁ A' f)
    (sy : roundCodes G a₀.H κ c Z₂ q Z₀ J₁ W₁ Z₁)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (menu : letterMenu G a₀ c q Z₀ ρ K L j S₁ S₂) (rd : V.mem ρ δ) (kr : V.mem κ ρ)
    (root : V.mem (V.ordered V.empty (V.ordered V.empty (V.ordered V.empty V.empty))) X)
    (tree : ∀ x y, levelTree a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) x y)) :
    challengeData a₀.ext (a₀.emb.j (V.app a₀.H δ)) a₀.F (a₀.emb.j ξ)
      (sectionLevels a₀.ext (a₀.emb.j X)) := by
  obtain ⟨Y,R,z⟩ := boardTable.make V δ (V.app a₀.H δ) S₁ S₂ d G₁
  have t := boardTable.totalLift a₀.emb (z.total sy h l d₀ menu root rd kr)
  refine ⟨_,_,_,_,lift_map a₀.emb d₀.1,t,?_⟩
  intro I L i m e
  obtain ⟨D₀,D₁,B,p⟩ := boardTable.run u v z a₀.emb m (fun _ w => (e _ w).2.2)
  refine ⟨_,_,_,_,B,p.play,?_⟩
  intro x y P _ _ g₀ o
  have eq (J) (j : a₀.ext.Map J a₀.ext.omega a₀.ext.omega)
      (k : ∀ n, a₀.ext.mem n a₀.ext.omega → a₀.ext.app J n = a₀.ext.app I (a₀.ext.app P n)) :=
    p.track (z.menu d₀.1 a₀.emb) d₀ g₀ o j (by
      intro n w
      rw [k _ w]
      exact ⟨(e _ (g₀.1.2 _ w).1).1,(e _ (g₀.1.2 _ w).1).2.1⟩)
  obtain ⟨J,j,k⟩ := sequence_of_choices g₀.1 i
  obtain ⟨_,_,r,a⟩ := eq _ j k
  refine ⟨_,g₀.1,?_,?_,?_⟩
  · intro n w
    obtain ⟨α,hα,he⟩ := (a₀.emb.members _ _).mp
      ((lift_map a₀.emb d₀.1).2 _ (m.2 _ (g₀.1.2 _ w).1).1).1
    rw [←he]
    exact Rise.trans_image a₀.emb (ord_mem l.1.1.1 hα).1
  · intro n w
    have s := a₀.ext.laws.infinity.1.2 _ w
    rw [←a _ w,←a _ s]
    exact (r.atIndex s).2 _ w rfl
  intro J j k
  obtain ⟨_,_,r,_⟩ := eq _ j k
  obtain ⟨_,_,c,_⟩ := r.descent sy h l d₀ menu rd kr (tree x y)
  exact ⟨_,_,_,c⟩

end IU13B2.Dyadic.InternalTree.Loom
