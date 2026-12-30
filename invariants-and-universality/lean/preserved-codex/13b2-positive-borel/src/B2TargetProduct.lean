import B2FixedRootOutcome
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

theorem targetNoInjection (V : ZFCModel.{0}) (A : V.obj) :
    ¬ V.AtMost (V.power A) A := by
  rintro ⟨f,m,i⟩
  obtain ⟨D,h⟩ := V.cut A (push f (V.env (V.power A)))
    (fun s => ∃ x, V.mem x (s 2) ∧ V.atPair (s 1) x (s 0) ∧ ¬ V.mem (s 0) x) (by sets16410)
  change ∀ x, V.mem x D ↔ V.mem x A ∧ ∃ y, V.mem y (V.power A) ∧ V.atPair f y x ∧ ¬ V.mem x y at h
  have d := (V.laws.power_spec A D).mpr (fun _ t => ((h _).mp t).1)
  obtain ⟨b,q⟩ := m.2 _ d
  have no (a : V.mem (V.app f D) D) : False := by
    obtain ⟨_,y,c,r,t⟩ := (h _).mp a
    exact t ((i y D c d (map_at m r)).symm ▸ a)
  exact no ((h _).mpr ⟨b,D,d,q,no⟩)

theorem targetProduct (h : Inaccessible V μ) (big : V.AtMost μ X)
    (p : V.Product A B T) (m : V.AtMost A X) (n : V.AtMost B X) :
    V.AtMost T X := by
  obtain ⟨u,o,d⟩ := V.laws.choice X
  obtain ⟨v,card,q,_⟩ := V.initial o
  have low := V.trans (small_of_equinum d) (small_of_equinum q)
  have back {x y} (eq : V.Equinum x y) : V.AtMost y x := by
    obtain ⟨f,m,i,s⟩ := eq
    obtain ⟨g,b,c,_⟩ := V.inverse m i s
    exact ⟨g,b,c⟩
  have inf : V.InfiniteCard v := by
    refine ⟨card,?_⟩
    by_cases y : V.mem v μ
    · obtain ⟨a,t,lt⟩ := h.2.2.2 _ y
      exact (targetNoInjection V v (V.trans lt
        (V.trans (sub_bound (h.1.1.1 _ t)) (V.trans big low)))).elim
    exact .inr ((ord_compare card.1 h.1.1).resolve_right y _ h.2.1)
  obtain ⟨P,j⟩ := V.cartesian v v
  exact V.trans (product_bound p j (V.trans m low) (V.trans n low))
    (V.trans (square inf j) (V.trans (back q) (back d)))


end IU13B2.Dyadic.InternalTree.Loom
