import B2KernelProfile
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



def fiberImage (V : ZFCModel.{0}) (A B f p : V.obj) :=
  ∀ x, V.mem x A → ∀ i, V.mem i (V.app p x) ↔
    ∃ y, V.mem y B ∧ V.mem y x ∧ V.atPair f y i

theorem fiberImage.make (m : V.Map f A Y) (B : V.obj) :
    ∃ p, V.Map p A (V.power Y) ∧ fiberImage V A B f p := by
  obtain ⟨R,r⟩ := V.relate A (V.power Y) (push B (V.env f)) (fun s =>
    ∀ i, V.mem i (s 1) ↔ ∃ y, V.mem y (s 2) ∧ V.mem y (s 0) ∧ V.atPair (s 3) y i)
      (by int16410)
  change V.Rel A (V.power Y) R (fun x z =>
    ∀ i, V.mem i z ↔ ∃ y, V.mem y B ∧ V.mem y x ∧ V.atPair f y i) at r
  apply select r
  intro x _
  obtain ⟨t,c⟩ := V.cut Y (push B (push f (V.env x))) (fun s =>
    ∃ y, V.mem y (s 1) ∧ V.mem y (s 3) ∧ V.atPair (s 2) y (s 0)) (by int16410)
  change ∀ i, V.mem i t ↔ V.mem i Y ∧ ∃ y, V.mem y B ∧ V.mem y x ∧ V.atPair f y i at c
  refine ⟨t,(V.laws.power_spec _ _).mpr (fun _ i => ((c _).mp i).1),fun i => (c _).trans ?_⟩
  exact ⟨And.right,fun p => ⟨by obtain ⟨_,_,_,d⟩ := p; exact (pair_domain m d).2,p⟩⟩

theorem fiberImage.read (m : V.Map f A Y) (im : fiberImage V A B f p)
    (tr : V.sub B A) (inj : V.InjOn f B) (u : V.mem x B) (w : V.mem y A) :
    V.mem (V.app f x) (V.app p y) ↔ V.mem x y := by
  refine (im _ w _).trans ⟨?_,fun i => ⟨_,u,i,(m.2 _ (tr _ u)).2⟩⟩
  rintro ⟨z,k,l,c⟩
  exact inj _ _ k u (map_at m c) ▸ l


end IU13B2.Dyadic.InternalTree.Loom
