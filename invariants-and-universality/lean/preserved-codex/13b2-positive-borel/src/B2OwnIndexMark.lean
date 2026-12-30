import B2OwnIndexReflect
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


theorem sizeKappaGood.large_cofinal (h : sizeKappaGood V κ)
    (k : V.Card κ) (u : V.mem V.omega κ) (s : V.sub B κ)
    (l : ∀ a, V.mem a κ → ∃ b, V.mem b B ∧ ¬V.mem b a) : V.AtMost κ B := by
  obtain ⟨X,J,p,v⟩ := h _ s
  obtain ⟨R,r⟩ := V.relate J B (V.env B) (fun t =>
    ¬V.mem (t 1) (t 0) ∧ ∀ y, V.mem y (t 1) → V.mem y (t 2) → V.mem y (t 0)) (by sets16410)
  change V.Rel J B R (fun i b => ¬V.mem b i ∧ ∀ y, V.mem y b → V.mem y B → V.mem y i) at r
  obtain ⟨f,m,c⟩ := select r (by
    intro i a
    obtain ⟨D,e⟩ := V.cut B (V.env i) (fun t => ¬V.mem (t 0) (t 1)) (by sets16410)
    change ∀ y, V.mem y D ↔ V.mem y B ∧ ¬V.mem y i at e
    obtain ⟨b,x,y⟩ := l i (p.ordinals _ a)
    obtain ⟨z,d,g⟩ := V.laws.foundation D (fun w => V.laws.empty_spec b (w ▸ (e b).mpr ⟨x,y⟩))
    exact ⟨z,((e _).mp d).1,((e _).mp d).2,fun t q j => Classical.byContradiction
      (fun bad => g t q ((e t).mpr ⟨j,bad⟩))⟩)
  have lt (i j) (a : V.mem i J) (b : V.mem j J) (ij : V.mem i j) :
      V.mem (V.app f i) j := by
    obtain ⟨y,q,yj,yi⟩ := p.reflect_cofinal k u s l b ij
    rcases k.1.2.2 _ _ (s _ q) (s _ (m.2 _ a).1) with e|e|e
    · rwa [← e]
    · exact (yi ((c _ a).2 _ e q)).elim
    exact (ord_mem k.1 (p.ordinals _ b)).1 _ yj _ e
  refine V.trans v ⟨f,m,?_⟩
  intro i j a b e
  rcases k.1.2.2 _ _ (p.ordinals _ a) (p.ordinals _ b) with x|x|x
  · exact x
  · exact ((c _ b).1 (e ▸ lt _ _ a b x)).elim
  exact ((c _ a).1 (e.symm ▸ lt _ _ b a x)).elim

end IU13B2.Dyadic.InternalTree.Loom
