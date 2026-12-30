import B2OwnPlayAfter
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


variable (p₀ : boardRun V P G₁ Q L D₀ D₁ B Y) (g₀ : gamePath V Y (boardStart V) D₀ D₁ y U)
variable (o : playRead V false U B x)
include p₀ g₀

include o

theorem boardRun.histories :
    ∃ M₂ J₂, V.Map M₂ V.omega P ∧ V.Map J₂ V.omega P ∧
      ∀ n, V.mem n V.omega →
        boardPost V V.empty U n (V.app M₂ n) (V.app J₂ n) ∧
          V.app M₂ n = V.app L (V.app U n) ∧ V.atPair Q (V.app M₂ n) (V.app J₂ n) := by
  obtain ⟨T₁,t⟩ := V.relate V.omega P (push V.empty (V.env U))
    (fun s => ∃ r, boardPost V (s 2) (s 3) (s 0) (s 1) r)
    (by unfold boardPost; simp only [boardAt.parts,boardPoint.components]; sets16410)
  obtain ⟨T₂,t'⟩ := V.relate V.omega P (push V.empty (V.env U))
    (fun s => ∃ m, boardPost V (s 2) (s 3) (s 0) m (s 1))
    (by unfold boardPost; simp only [boardAt.parts,boardPoint.components]; sets16410)
  change V.Rel V.omega P T₁ (fun n m => ∃ r, boardPost V V.empty U n m r) at t
  change V.Rel V.omega P T₂ (fun n r => ∃ m, boardPost V V.empty U n m r) at t'
  have total (n) (w : V.mem n V.omega) :
      ∃ m r, V.mem m P ∧ V.mem r P ∧ boardPost V V.empty U n m r := by
    obtain ⟨_,_,_,_,l,_,_⟩ := p₀.lines g₀ o _ w
    obtain ⟨_,_,v⟩ := p₀.current g₀ w l
    exact ⟨_,_,(p₀.names.2 _ (g₀.1.2 _ w).1).1,v.member,(p₀.post g₀ w v).mpr ⟨rfl,rfl⟩⟩
  obtain ⟨M₂,m,c⟩ := select t (fun n w => by
    obtain ⟨_,_,a,_,b⟩ := total n w
    exact ⟨_,a,_,b⟩)
  obtain ⟨J₂,j,d⟩ := select t' (fun n w => by
    obtain ⟨_,_,_,a,b⟩ := total n w
    exact ⟨_,a,_,b⟩)
  refine ⟨_,_,m,j,?_⟩
  intro n w
  obtain ⟨_,_,_,_,l,_,_⟩ := p₀.lines g₀ o _ w
  obtain ⟨_,_,v⟩ := p₀.current g₀ w l
  obtain ⟨_,u⟩ := c _ w
  obtain ⟨_,u'⟩ := d _ w
  have b := ((p₀.post g₀ w v).mp u).1
  have e := ((p₀.post g₀ w v).mp u').2
  rw [b,e]
  exact ⟨(p₀.post g₀ w v).mpr ⟨rfl,rfl⟩,rfl,v.reply⟩

end IU13B2.Dyadic.InternalTree.Loom
