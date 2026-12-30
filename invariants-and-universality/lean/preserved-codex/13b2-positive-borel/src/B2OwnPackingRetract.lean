import B2OwnPackingDefine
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


def wordRetract (V : ZFCModel.{0}) (B R : V.obj) :=
  ∀ x y, V.atPair R (V.ordered x x) y → V.mem y B ∧ (V.mem x B → y = x)

theorem wordRetract.make (u : V.sub B W) (d : V.mem b B) (p : V.Product W W P) :
    ∃ R, V.Map R P W ∧ wordRetract V B R := by
  obtain ⟨_,c⟩ := V.relate P W (V.env B)
    (fun s => V.mem (s 1) (s 2) ∧ ∀ z, s 0 = V.ordered z z → V.mem z (s 2) → s 1 = z)
    (by sets16410)
  change V.Rel P W _ (fun x y => V.mem y B ∧ ∀ z, x = V.ordered z z → V.mem z B → y = z) at c
  obtain ⟨R,m,e⟩ := select c (by
    intro i l
    obtain ⟨x,y,h,_,rfl⟩ := (p _).mp l
    by_cases w : V.mem x B
    · exact ⟨_,h,w,fun _ a _ => (ordered_inj a).1⟩
    exact ⟨_,u _ d,d,fun _ a q => (w ((ordered_inj a).1.symm ▸ q)).elim⟩)
  refine ⟨R,m,?_⟩
  intro x y a
  rw [← map_at m a]
  have r := e _ (pair_domain m a).1
  exact ⟨r.1,r.2 x rfl⟩

def wordPairer (V : ZFCModel.{0}) (Q : V.obj) :=
  ∀ x y, V.atPair Q x y → y = x

theorem wordPairer.make (p : V.Product W W P) (w : orderedClosed V W) :
    ∃ Q, V.Map Q P W ∧ wordPairer V Q := by
  obtain ⟨_,c⟩ := V.relate P W (V.env V.empty) (fun s => s 1 = s 0) (by sets16410)
  change V.Rel P W _ (fun x y => y = x) at c
  obtain ⟨Q,m,e⟩ := select c (by
    intro i l
    obtain ⟨x,y,h,k,rfl⟩ := (p _).mp l
    exact ⟨_,w x y h k,rfl⟩)
  exact ⟨Q,m,fun _ _ a => (map_at m a).symm.trans (e _ (pair_domain m a).1)⟩

end IU13B2.Dyadic.InternalTree.Loom
