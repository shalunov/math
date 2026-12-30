import B2CompressOrdinals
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



def compressedRule (V : ZFCModel.{0}) (A j f : V.obj) :=
  ∀ x, V.mem x A → ∀ z, V.mem z (compressedValue V j f x) ↔ z = V.succ (V.app j x) ∨
    ∃ y, V.mem y A ∧ V.mem y x ∧ z = compressedValue V j f y

theorem compressedRule.noOrdinal (h : compressedRule V A j f) (a : V.mem x A) :
    ¬ V.Ordinal (compressedValue V j f x) := by
  intro o
  have ne {y} (b : V.mem y A) := nonempty_set ((h _ b _).mpr (.inl rfl))
  obtain ⟨p,u,d⟩ := V.laws.foundation _ (ne a)
  have z : p = V.empty := V.laws.ext _ _ fun i => ⟨fun l =>
    (d _ l (o.1 _ u _ l)).elim,fun l => (V.laws.empty_spec _ l).elim⟩
  rcases (h _ a _).mp u with rfl|⟨y,b,_,rfl⟩
  · exact nonempty_set (at_top _ _) z
  exact ne b z

theorem compressedRule.injective (h : compressedRule V A j f) (o : V.Ordinal β)
    (m : V.Map j A β) (inj : V.InjOn j A) (a : V.mem x A) (b : V.mem y A)
    (e : compressedValue V j f x = compressedValue V j f y) : x = y := by
  have t := (h _ a _).mpr (.inl rfl)
  rw [e] at t
  rcases (h _ b _).mp t with l|⟨z,c,_,l⟩
  · exact inj _ _ a b (diagramTag.strict o (m.2 _ a).1 (m.2 _ b).1 l)
  exact (h.noOrdinal c (l ▸ sharp_succ_ordinal (ord_mem o (m.2 _ a).1))).elim

theorem compressedRule.faithful (h : compressedRule V A j f) (o : V.Ordinal β)
    (m : V.Map j A β) (inj : V.InjOn j A) (a : V.mem x A) (b : V.mem y A) :
    V.mem (compressedValue V j f x) (compressedValue V j f y) ↔ V.mem x y := by
  refine (h _ b _).trans ⟨?_,fun l => Or.inr ⟨_,a,l,rfl⟩⟩
  rintro (l|⟨z,c,d,l⟩)
  · exact (h.noOrdinal a (l.symm ▸ sharp_succ_ordinal (ord_mem o (m.2 _ b).1))).elim
  exact (h.injective o m inj a c l).symm ▸ d


end IU13B2.Dyadic.InternalTree.Loom
