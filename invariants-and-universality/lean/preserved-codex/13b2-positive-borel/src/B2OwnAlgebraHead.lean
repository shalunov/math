import B2OwnAlgebraInitial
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


def readsFirst (V : ZFCModel.{0}) (R : V.obj) :=
  ∀ t y, V.atPair R (V.ordered t t) y → ∀ a, soleValue V t V.empty a → y = a

theorem readsFirst.make (w : V.isTrans W) (p : V.Product W W P) :
    ∃ R, V.Map R P W ∧ readsFirst V R := by
  obtain ⟨_,c⟩ := V.relate P W (V.env V.empty)
    (fun s => ∀ t a, s 0 = V.ordered t t → soleValue V t (s 2) a → s 1 = a)
    (by unfold soleValue; sets16410)
  change V.Rel P W _ (fun x y => ∀ t a, x = V.ordered t t → soleValue V t V.empty a → y = a) at c
  obtain ⟨R,m,b⟩ := select c (by
    intro z l
    obtain ⟨x,y,t,_,rfl⟩ := (p _).mp l
    by_cases a : ∃ i, soleValue V x V.empty i
    · obtain ⟨i,g⟩ := a
      refine ⟨i,(sharp_ambient_ordered_mem_fields w (w _ t _ g.1)).2,?_⟩
      intro r k h l
      rw [←(ordered_inj h).1] at l
      exact g.single l
    refine ⟨x,t,?_⟩
    intro r k h l
    rw [←(ordered_inj h).1] at l
    exact (a ⟨_,l⟩).elim)
  refine ⟨R,m,?_⟩
  intro z y e a l
  rw [← map_at m e]
  exact b _ (pair_domain m e).1 z a rfl l

theorem containsRows.first (a : containsRows V κ W A) (d : actsOnWords V κ W A R)
    (k : readsFirst V R) :
    ∃ g, V.mem g A ∧ wordOperation V κ W (V.succ V.empty) g ∧
      ∀ t, risingTuple V (V.succ V.empty) κ t → V.app g t = V.app t V.empty := by
  obtain ⟨f,u,r⟩ := a
  have s := V.laws.infinity.1.2 _ V.laws.infinity.1.1
  obtain ⟨p,z⟩ := r _ s
  obtain ⟨g,v,q,e⟩ := d _ _ _ s u u p p
  refine ⟨g,v,q,?_⟩
  intro t l
  have y := e t l
  rw [z _ l] at y
  exact k _ _ y _ (soleValue.fromMap l.1 (at_top _ _))

end IU13B2.Dyadic.InternalTree.Loom
