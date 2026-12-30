import B2OwnIndexAppend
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


theorem shiftRow.ordinal (h : shiftRow V i a f y) (r : V.Ordinal i)
    (m : V.Map f a y) (d : ∀ t, V.mem t a → V.Ordinal (V.app f t))
    (b : ∀ t, V.mem t a → shiftRow V i t f (V.app f t)) (o : V.Ordinal a) :
    V.Ordinal y := by
  have ord (x) (u : V.mem x y) : V.Ordinal x := by
    rcases h.2.2 _ u with v|⟨t,w,p⟩
    · exact ord_mem r v
    rw [← map_at m p]
    exact d _ w
  refine ⟨?_,fun _ u => (ord _ u).1,?_⟩
  · intro x u z v
    rcases h.2.2 _ u with t|⟨t,w,p⟩
    · exact h.1 _ (r.1 _ t _ v)
    rw [← map_at m p] at v
    rcases (b _ w).2.2 _ v with q|⟨k,l,s⟩
    · exact h.1 _ q
    rw [← map_at m s]
    exact (m.2 _ (o.1 _ w _ l)).1
  intro x z u v
  rcases V.ord_compare (ord _ u) (ord _ v) with s|s
  · rcases V.ord_compare (ord _ v) (ord _ u) with p|p
    · exact .inl (V.laws.ext _ _ (fun _ => ⟨p _,s _⟩))
    exact .inr (.inr p)
  exact .inr (.inl s)

theorem markTower.total (h : markTower V κ B F X) (r : V.mem i κ) :
    ∀ a, V.mem a κ → ∃ y, V.mem y X ∧ V.Ordinal y ∧ ∃ f, V.mem f X ∧ shiftGraph V i a y f := by
  obtain ⟨D,e⟩ := V.cut κ (push i (V.env X)) (fun s =>
    ¬∃ y, V.mem y (s 2) ∧ V.Ordinal y ∧ ∃ f, V.mem f (s 2) ∧ shiftGraph V (s 1) (s 0) y f)
    (by unfold shiftGraph shiftRow; sets16410)
  change ∀ a, V.mem a D ↔ V.mem a κ ∧ ¬∃ y, V.mem y X ∧ V.Ordinal y ∧
    ∃ f, V.mem f X ∧ shiftGraph V i a y f at e
  intro a t
  by_contra no
  obtain ⟨j,u,q⟩ := V.laws.foundation D (fun w => V.laws.empty_spec a (w ▸ (e a).mpr ⟨t,no⟩))
  obtain ⟨v,p⟩ := (e _).mp u
  have o := h.regular.1.1
  have earlier (x) (m : V.mem x j) := Classical.byContradiction
    (fun z => q x m ((e _).mpr ⟨o.1 _ v _ m,z⟩))
  obtain ⟨y,l,f,z,b⟩ := h.append r v (by
    intro x w
    obtain ⟨y,a,_,q⟩ := earlier x w
    exact ⟨y,a,q⟩)
  apply p
  refine ⟨y,l,b.2.1.ordinal (ord_mem o r) b.1 ?_ (fun _ w => b.lower w) (ord_mem o v),f,z,b⟩
  intro x w
  obtain ⟨_,_,d,_,_,c⟩ := earlier x w
  rwa [c.at b (ord_mem o v) w]

end IU13B2.Dyadic.InternalTree.Loom
