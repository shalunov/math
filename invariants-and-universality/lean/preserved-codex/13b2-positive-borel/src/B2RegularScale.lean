import B2RegularAbundance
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



theorem regularScale (h : Inaccessible V κ) (v : levels V κ H) (b : V.mem β κ) :
    ∃ g, V.Map g κ κ ∧ (∀ x, V.mem x κ → V.mem β (V.app g x) ∧
      V.Cofinality (V.app g x) (V.app g x)) ∧
      ∀ x y, V.mem x y → V.mem y κ → V.mem (V.app g x) (V.app g y) := by
  obtain ⟨I,u,s',high⟩ := regularTail h v b
  obtain ⟨D,c,o,m,t,l,r⟩ := ordinal_suborder h.1.1 u
  obtain ⟨_,z⟩ := V.relate D I (V.env c) (fun a => V.atPair (a 2) (a 1) (a 0)) (by sets16410)
  obtain ⟨g,w,f⟩ := select z (by
    intro x y
    obtain ⟨i,a,rfl⟩ := t _ y
    exact ⟨_,a,(m.2 _ a).2⟩)
  have e (i) (a : V.mem i D) : V.app c (V.app g i) = i := map_at m (f _ a)
  have p : V.sub κ D := by
    apply (V.ord_compare o h.1.1).resolve_right
    intro d
    refine h.2.2.1.2.2 D d ⟨g,⟨w.1,fun _ a => ⟨u _ (w.2 _ a).1,(w.2 _ a).2⟩⟩,?_⟩
    intro j a
    obtain ⟨i,b',y⟩ := high j a
    have k := (m.2 _ b').1
    have eq := l _ _ (w.2 _ k).1 b' (e _ k)
    exact ⟨_,k,.inr (eq.symm ▸ y)⟩
  obtain ⟨g',m',t'⟩ := chartRestrict w p u
  refine ⟨_,m',fun i iw => (t' _ iw).symm ▸ s' _ (w.2 _ (p _ iw)).1,?_⟩
  intro i j ij jw
  have iw := h.1.1.1 _ jw _ ij
  rw [t' _ iw,t' _ jw,← r _ _ (w.2 _ (p _ iw)).1 (w.2 _ (p _ jw)).1,
    e _ (p _ iw),e _ (p _ jw)]
  exact ij


end IU13B2.Dyadic.InternalTree.Loom
