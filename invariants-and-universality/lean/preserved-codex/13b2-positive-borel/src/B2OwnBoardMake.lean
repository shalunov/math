import B2OwnBoardTable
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


def boardOption (V : ZFCModel.{0}) (δ a S₁ S₂ d u m : V.obj) :=
  ∃ n x y M₁ J, u = boardPoint V a n x y M₁ J ∧ canIssue V δ a S₁ S₂ d n x y M₁ J m

theorem boardTable.make (V : ZFCModel.{0}) (δ P S₁ S₂ d G : V.obj) :
    ∃ Y R, boardTable V δ P S₁ S₂ d G Y R := by
  obtain ⟨Y,h⟩ := coreSet V P G
  obtain ⟨R,e⟩ := V.relate Y P (push δ (push V.empty (push S₁ (push S₂ (V.env d)))))
    (fun s => boardOption V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1)) (by
      unfold boardOption canIssue legalLetter upToNow
      simp only [boardPoint.components,moveTag.components,pairColumn,takeBits]
      sets16410)
  change V.Rel Y P R (boardOption V δ V.empty S₁ S₂ d) at e
  refine ⟨Y,R,h,?_⟩
  intro n x y M₁ J r m w
  have q := (h _).mpr ⟨n,x,y,M₁,J,rfl,r⟩
  rw [e.2 _ _ q w]
  constructor
  · rintro ⟨_,_,_,_,_,t,p⟩
    obtain ⟨_,rfl,rfl,rfl,rfl,rfl⟩ := boardPoint.inj t
    exact p
  exact fun v => ⟨_,_,_,_,_,rfl,v⟩

end IU13B2.Dyadic.InternalTree.Loom
