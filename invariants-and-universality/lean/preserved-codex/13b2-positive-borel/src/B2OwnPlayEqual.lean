import B2OwnPlayPrefix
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
theorem boardRun.prefixes (a : V.Map M₂ V.omega P) (b : V.Map J₂ V.omega P)
    (h : ∀ n, V.mem n V.omega → boardPost V V.empty U n (V.app M₂ n) (V.app J₂ n)) :
    ∀ n, V.mem n V.omega → boardPrefix V V.empty U M₂ J₂ n := by
  apply boardPrefix.all
  intro n w prev x₁ y₁ M₁ J t i e m r j k
  obtain ⟨_,_,_,_,l,_,_⟩ := p₀.lines g₀ o _ w
  obtain ⟨_,_,v⟩ := p₀.current g₀ w l
  obtain ⟨_,s,_,_⟩ := p₀.progress g₀ w v
  obtain ⟨_,_,rfl,rfl⟩ := s.unique g₀.1 t
  rcases (V.mem_succ _ _).mp e with q|rfl
  · have ne : i ≠ n := fun e => IU16410.not_self V n (e ▸ q)
    exact prev _ _ _ _ l _ q _ _
      ((recordAdd.read.mp j).resolve_right fun c => ne c.1)
      ((recordAdd.read.mp k).resolve_right fun c => ne c.1)
  obtain ⟨e,f⟩ := (p₀.post g₀ w v).mp (h _ w)
  have jm := ((recordAdd.read.mp j).resolve_left
    fun e => IU16410.not_self _ _ (pair_domain v.valid.issues e).1).2
  have km := ((recordAdd.read.mp k).resolve_left
    fun e => IU16410.not_self _ _ (pair_domain v.valid.answers e).1).2
  rw [jm,km,←e,←f]
  exact ⟨(a.2 _ w).2,(b.2 _ w).2⟩

end IU13B2.Dyadic.InternalTree.Loom
