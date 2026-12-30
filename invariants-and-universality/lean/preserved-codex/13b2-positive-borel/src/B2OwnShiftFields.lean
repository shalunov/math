import B2OwnShiftAdmissible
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


theorem wordCell.fields (d : ∀ x, V.mem x U ↔ wordCell V κ W A V.omega x) :
    ∃ N Z F, V.Map N U V.omega ∧ (∃ D, V.Map Z U D) ∧ V.Map F U A ∧
      ∀ x n z f, V.mem x U → x = V.ordered n (V.ordered z f) →
        V.app N x = n ∧ V.app Z x = z ∧ V.app F x = f := by
  obtain ⟨P,p⟩ := V.cartesian V.omega κ
  obtain ⟨_,a⟩ := V.relate U V.omega (V.env A)
    (fun s => ∃ y, s 0 = V.ordered (s 1) y) (by sets16410)
  obtain ⟨_,b⟩ := V.relate U (V.power P) (V.env A)
    (fun s => ∃ n y f, s 0 = V.ordered n y ∧ y = V.ordered (s 1) f) (by sets16410)
  obtain ⟨_,c⟩ := V.relate U A (V.env A)
    (fun s => ∃ n y z, s 0 = V.ordered n y ∧ y = V.ordered z (s 1)) (by sets16410)
  obtain ⟨N,m,e⟩ := select a (by
    intro x u
    obtain ⟨n,_,_,⟨_,rfl,rfl⟩,w,_⟩ := (d _).mp u
    exact ⟨n,w,_,rfl⟩)
  obtain ⟨Z,l,r⟩ := select b (by
    intro x u
    obtain ⟨n,z,f,⟨_,rfl,rfl⟩,w,t,_⟩ := (d _).mp u
    exact ⟨z,finiteWord.bound p w t.1,n,_,f,rfl,rfl⟩)
  obtain ⟨F,k,v⟩ := select c (by
    intro x u
    obtain ⟨n,z,f,⟨_,rfl,rfl⟩,_,_,t,_⟩ := (d _).mp u
    exact ⟨f,t,n,_,z,rfl,rfl⟩)
  refine ⟨N,Z,F,m,⟨_,l⟩,k,?_⟩
  rintro x n z f u rfl
  obtain ⟨_,q⟩ := e _ u
  obtain ⟨_,_,_,q',rfl⟩ := r _ u
  obtain ⟨_,_,_,q'',rfl⟩ := v _ u
  exact ⟨(ordered_inj q).1.symm,(ordered_inj (ordered_inj q').2).1.symm,
    (ordered_inj (ordered_inj q'').2).2.symm⟩

end IU13B2.Dyadic.InternalTree.Loom
