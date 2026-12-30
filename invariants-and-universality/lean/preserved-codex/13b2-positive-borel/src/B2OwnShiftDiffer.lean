import B2OwnShiftReflect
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


theorem distinguishes.make (v : V.isTrans W) (p : V.Product W W P) :
    ∃ D, V.Map D P W ∧ distinguishes V D := by
  obtain ⟨R,q⟩ := V.relate P W (V.env W)
    (fun s => ∃ x y, s 0 = V.ordered x y ∧ (x = y ∨ ¬(V.mem (s 1) x ↔ V.mem (s 1) y)))
    (by sets16410)
  change V.Rel P W R (fun z a => ∃ x y, z = V.ordered x y ∧ (x = y ∨ ¬(V.mem a x ↔ V.mem a y))) at q
  obtain ⟨D,m,l⟩ := select q (by
    intro z k
    obtain ⟨x,y,a,b,rfl⟩ := (p _).mp k
    by_cases e : x = y
    · exact ⟨x,a,x,y,rfl,.inl e⟩
    by_contra d
    apply e
    apply V.laws.ext
    intro c
    constructor
    · intro s
      by_contra n
      exact d ⟨c,v _ a _ s,x,y,rfl,.inr (fun h => n (h.mp s))⟩
    intro s
    by_contra n
    exact d ⟨c,v _ b _ s,x,y,rfl,.inr (fun h => n (h.mpr s))⟩)
  refine ⟨D,m,?_⟩
  intro a b c u n
  obtain ⟨x,y,e,h⟩ := l _ (pair_domain m u).1
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  rw [← map_at m u]
  exact h.resolve_left n

end IU13B2.Dyadic.InternalTree.Loom
