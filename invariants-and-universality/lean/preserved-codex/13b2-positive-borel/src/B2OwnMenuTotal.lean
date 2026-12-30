import B2OwnMenuMany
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
variable {MM : a₀.ext.obj}

theorem roundCodes.total
    (s : roundCodes G a₀.H κ c Z₂ q Z₀ G₁ W₁ Z₁)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (menu : letterMenu G a₀ c q Z₀ ρ K L j S₁ S₂)
    (root : V.mem (V.ordered V.empty (V.ordered V.empty (V.ordered V.empty V.empty))) X)
    (rd : V.mem ρ δ) (kr : V.mem κ ρ)
    (bound : a₀.ext.mem bb (a₀.emb.j δ)) (x y M₁ J k : a₀.ext.obj) :
    ∃ m, a₀.ext.mem m (a₀.emb.j (V.app a₀.H δ)) ∧
      a₀.ext.mem bb (a₀.ext.app (a₀.emb.j d) m) ∧
      legalLetter a₀.ext (a₀.emb.j δ) a₀.ext.empty (a₀.emb.j S₁) (a₀.emb.j S₂) x y M₁ J k m := by
  obtain ⟨θ,td,rfl⟩ := (a₀.emb.members _ _).mp bound
  obtain ⟨m,μ,ms,gt,_,eq⟩ := s.startsAbove h l d₀ menu root rd kr td
  obtain ⟨md,op⟩ := (menu.first m).mp ms
  obtain ⟨κ,N,tag,_,kd,_⟩ := startEntry.test.mp op
  refine ⟨_,(a₀.emb.mem _ _).mpr md,?_,_,_,_,_,_,(moveTag.lift a₀.emb).mpr tag,
    (a₀.emb.mem _ _).mpr kd,.inl ⟨(a₀.emb.mem _ _).mpr ms,a₀.emb.zero⟩⟩
  rwa [lift_app a₀.emb d₀.1 md,eq,a₀.emb.mem]

end IU13B2.Dyadic.InternalTree.Loom
