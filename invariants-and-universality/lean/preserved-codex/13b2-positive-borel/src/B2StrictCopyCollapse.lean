import B2StrictCopyHull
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


theorem innerHull.separates (h : innerHull V B A)
    (m : V.mem x A) (n : V.mem y A) (d : x ≠ y) :
    ∃ z, V.mem z A ∧ Separates V z x y := by
  have u {x y z} (a : V.mem x A) (b : V.mem y A) (p : V.mem z x) (q : ¬V.mem z y) :
      ∃ t, V.mem t A ∧ V.mem t x ∧ ¬V.mem t y := by
    obtain ⟨w,e,v⟩ := h.witness (.imp (.imp (.mem 0 1) (.mem 0 2)) .bot) (push x (V.env y))
      (by rintro (_|i); exact a; exact b) (h.trans _ (h.sub _ a) _ p) (fun f => q (f p))
    change ¬ (V.mem w x → V.mem w y) at v
    exact ⟨_,e,by_contra (fun r => v (fun t => (r t).elim)),fun r => v (fun _ => r)⟩
  by_contra t
  apply d
  apply V.laws.ext
  intro z
  constructor
  · intro p
    by_contra q
    obtain ⟨w,g,l⟩ := u m n p q
    exact t ⟨_,g,.inl l⟩
  intro p
  by_contra q
  obtain ⟨w,g,l⟩ := u n m p q
  exact t ⟨_,g,.inr l⟩

theorem innerHull.shrink (h : innerHull V B A) : ∃ T f, innerIso V B A T f := by
  obtain ⟨T,f,c⟩ := collapse_extensional_factor_image (fun _ _ x y z => h.separates x y z)
  exact ⟨T,f,h,c.1,c.2.1,c.2.2.1,c.2.2.2.1,c.2.2.2.2⟩

theorem innerIso.back (h : innerIso V B A T f) :
    ∃ j, innerEmbedding V T B j ∧ V.Map j T A ∧ V.Onto j T A ∧
      ∀ x, V.mem x A → V.app j (V.app f x) = x := by
  obtain ⟨j,m,i,o,c⟩ := ZFCModel.inverse h.map h.inj h.onto
  refine ⟨j,⟨h.target,h.trans,fixedMapUp h.sub m,i,?_⟩,m,o,c⟩
  intro φ s w
  have q : V.app f ∘ (V.app j ∘ s) = s := by
    funext k
    obtain ⟨x,z,p⟩ := h.onto _ (w k)
    simp only [Function.comp_apply,← p,c _ z]
  have a := h.vaught φ (V.app j ∘ s) (fun k => (m.2 _ (w k)).1)
  rwa [q,iff_comm] at a

end IU13B2.Dyadic.InternalTree.Loom
