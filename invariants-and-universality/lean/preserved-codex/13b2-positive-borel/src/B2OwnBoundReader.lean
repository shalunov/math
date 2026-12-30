import B2OwnBoundPoint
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

variable {M₁ M₂ J₂ x₁ y₁ X₁ X₂ O₁ O₂ R₂ : V.obj}
variable {s₁ : arenaSetup a₂ D i J K F A f}

variable {s₂ s₃ s₄ : turnState V} {b₂ b₃ b₄ : turnRecord V} {bit : Prop}

theorem deskSpace.reader (h : deskSpace a₂ D J Z X) :
    ∃ N L R, deskRead V X N L R := by
  obtain ⟨A,a⟩ := V.relate X V.omega (V.env V.empty)
    (fun s => ∃ x y, deskPoint V (s 2) (s 0) (s 1) x y)
    (ZFCModel.D.some (ZFCModel.D.some (deskPoint.definable V 7 2 3 1 0)))
  obtain ⟨B,b⟩ := V.relate X (C V) (V.env V.empty)
    (fun s => ∃ n y, deskPoint V (s 2) (s 0) n (s 1) y)
    (ZFCModel.D.some (ZFCModel.D.some (deskPoint.definable V 7 2 1 3 0)))
  obtain ⟨C₁,c⟩ := V.relate X (C V) (V.env V.empty)
    (fun s => ∃ n x, deskPoint V (s 2) (s 0) n x (s 1))
    (ZFCModel.D.some (ZFCModel.D.some (deskPoint.definable V 7 2 1 0 3)))
  change V.Rel X V.omega A (fun q n => ∃ x y, deskPoint V V.empty q n x y) at a
  change V.Rel X (C V) B (fun q x => ∃ n y, deskPoint V V.empty q n x y) at b
  change V.Rel X (C V) C₁ (fun q y => ∃ n x, deskPoint V V.empty q n x y) at c
  obtain ⟨N,z,m⟩ := select a (by
    intro q v
    obtain ⟨s,t,r,_,rfl⟩ := (h q).mp v
    exact ⟨_,(pathNow.state r.1).time,_,_,deskPoint.head s t⟩)
  obtain ⟨L,u,l⟩ := select b (by
    intro q v
    obtain ⟨s,t,r,_,rfl⟩ := (h q).mp v
    have w := pathNow.state r.1
    exact ⟨_,(V.laws.power_spec _ _).mpr (fun _ e =>
      V.omega_ord.1 _ w.time _ (w.first _ e)),_,_,deskPoint.head s t⟩)
  obtain ⟨R,v,k⟩ := select c (by
    intro q v
    obtain ⟨s,t,r,_,rfl⟩ := (h q).mp v
    have w := pathNow.state r.1
    exact ⟨_,(V.laws.power_spec _ _).mpr (fun _ e =>
      V.omega_ord.1 _ w.time _ (w.second _ e)),_,_,deskPoint.head s t⟩)
  refine ⟨_,_,_,z,u,v,fun s t o => ?_⟩
  obtain ⟨_,_,e⟩ := m _ o
  obtain ⟨_,_,e₁⟩ := l _ o
  obtain ⟨_,_,e₂⟩ := k _ o
  exact ⟨e.only.1.symm,e₁.only.2.1.symm,e₂.only.2.2.symm⟩

end IU13B2.Dyadic.InternalTree.Loom
