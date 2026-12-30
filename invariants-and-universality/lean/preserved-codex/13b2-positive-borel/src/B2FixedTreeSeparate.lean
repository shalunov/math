import B2FixedTreePoint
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

theorem fixedClass.separate (c : fixedClass a₁ D B q)
    (ka : V.mem a₁.K A) (a : chartLists V A) (m : fixedSelect V A)
    (u : V.mem x B) (v : V.mem y B) (n : x ≠ y) :
    ∃ w, V.mem w B ∧ Separates V w x y := by
  obtain ⟨i,r⟩ := a₁.raw
  have aux x y (u : V.mem x B) (v : V.mem y B) z
      (h : V.mem z (V.app i x)) (l : ¬ V.mem z (V.app i y)) :
      ∃ w, V.mem w B ∧ V.mem w x ∧ ¬V.mem w y := by
    obtain ⟨p,b,rfl⟩ := c.onto _ u
    obtain ⟨t,d,rfl⟩ := c.onto _ v
    rw [c.agree _ b] at h ⊢
    rw [c.agree _ d] at l ⊢
    obtain ⟨w,k,j,g⟩ := fixedSource.separate r ka a m ((c.points _).mp b)
      ((c.points _).mp d) h l
    have s := (c.points _).mpr k
    exact ⟨_,c.agree _ s ▸ (c.quotient.2 _ s).1,j,g⟩
  by_contra bad
  apply n
  apply r.el.2.1 _ _ (c.values _ u) (c.values _ v)
  apply V.laws.ext
  intro z
  constructor
  · intro p
    by_contra l
    obtain ⟨w,s,b⟩ := aux _ _ u v z p l
    exact bad ⟨w,s,.inl b⟩
  intro p
  by_contra l
  obtain ⟨w,s,b⟩ := aux _ _ v u z p l
  exact bad ⟨w,s,.inr b⟩

structure fixedQuotient (a : localMove V δ W H κ ℓ θ R Y j A)
    (D T f p : V.obj) : Prop where
  stock : ∀ x, V.mem x D ↔ fixedSource a x
  domains : ∀ g s, V.mem (V.ordered g s) D → V.mem g A ∧
    ∃ C U, V.mem C A ∧ V.sub C a.K ∧ V.Map g C A ∧ V.atPair a.E₁ C U ∧ V.mem s U
  target : V.isTrans T
  map : V.Map p D T
  onto : V.Onto p D T
  atoms : ∀ x y, V.mem x D → V.mem y D → ∀ b,
    fixedReadIn V A a.E₂ x y b ↔ testAt V b (V.app p x) (V.app p y)
  arrow : V.Map f A T
  faithful : V.InjOn f A
  mem : ∀ x y, V.mem x A → V.mem y A → (V.mem (V.app f x) (V.app f y) ↔ V.mem x y)
  constants : ∀ x, V.mem x A → ∃ g, V.mem (V.ordered g V.empty) D ∧
    SeedConstant V (V.succ V.empty) A g x ∧ V.app p (V.ordered g V.empty) = V.app f x

end IU13B2.Dyadic.InternalTree.Loom
