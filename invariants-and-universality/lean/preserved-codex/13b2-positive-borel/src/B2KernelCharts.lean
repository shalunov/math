import B2KernelImage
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



theorem fiberImage.point (m : V.Map f A Y) (im : fiberImage V A A f p)
    (s' : V.sub B A) (c : V.Map j B P) (n : V.InjOn j B)
    (h : ∀ x, V.mem x A → profileAt V B j x (V.app f x))
    (u : V.mem x A) (w : V.mem y B) :
    V.mem (V.app f x) (V.app p y) ↔ V.mem x y := by
  refine (im _ (s' _ w) _).trans ⟨?_,fun i => ⟨_,u,i,(m.2 _ u).2⟩⟩
  rintro ⟨z,k,l,d⟩
  apply ((h _ u).read c n w).mp
  rw [← map_at m d]
  exact ((h _ k).read c n w).mpr l

theorem fiberImage.injective (m : V.Map f A Y) (im : fiberImage V A A f p)
    (tr : V.isTrans A) (s' : V.sub B A) (c : V.Map j B P) (n : V.InjOn j B)
    (h : ∀ x, V.mem x A → profileAt V B j x (V.app f x)) : V.InjOn p B := by
  intro x y u w e
  apply V.laws.ext
  intro i
  have eq (a : V.mem i A) : V.mem i x ↔ V.mem i y := by
    rw [← im.point m s' c n h a u,← im.point m s' c n h a w,e]
  exact ⟨fun d => (eq (tr _ (s' _ u) _ d)).mp d,fun d => (eq (tr _ (s' _ w) _ d)).mpr d⟩

theorem fiberImage.decode (m : V.Map f A Y) (im : fiberImage V A A f p)
    (pm : V.Map p A R) (tr : V.isTrans A) (a : V.mem B A) (c : V.Map j B P) (n : V.InjOn j B)
    (h : ∀ x, V.mem x A → profileAt V B j x (V.app f x)) (U : V.obj) :
    ∃ g, V.Map g U A ∧ ∀ i x, V.mem i U → V.mem x B →
      (V.mem i (V.app p x) ↔ V.mem (V.app g i) x) := by
  obtain ⟨R,r⟩ := V.relate U A (push B (V.env p)) (fun s =>
    ∀ x, V.mem x (s 2) → ∃ y, V.atPair (s 3) x y ∧ (V.mem (s 0) y ↔ V.mem (s 1) x))
      (by int16410)
  change V.Rel U A R (fun i z => ∀ x, V.mem x B → ∃ y, V.atPair p x y ∧
      (V.mem i y ↔ V.mem z x)) at r
  have s' := tr _ a
  have choice' : ∀ i, ∃ z, V.mem z A ∧ ∀ x, V.mem x B → (V.mem i (V.app p x) ↔ V.mem z x) := by
    intro i
    by_cases b : ∃ z, V.mem z A ∧ V.app f z = i
    · obtain ⟨z,d,rfl⟩ := b
      exact ⟨_,d,fun _ u => im.point m s' c n h d u⟩
    refine ⟨_,a,fun x u => ⟨?_,fun l => (profileAt.asym u l).elim⟩⟩
    intro l
    obtain ⟨z,d,_,e⟩ := (im _ (s' _ u) _).mp l
    exact (b ⟨_,d,map_at m e⟩).elim
  obtain ⟨g,m',t⟩ := select r (fun i _ => by
    obtain ⟨z,d,k⟩ := choice' i
    exact ⟨_,d,fun _ u => ⟨_,(pm.2 _ (s' _ u)).2,k _ u⟩⟩)
  refine ⟨g,m',?_⟩
  intro i x u w
  obtain ⟨y,k,d⟩ := t _ u _ w
  rw [map_at pm k]
  exact d


end IU13B2.Dyadic.InternalTree.Loom
