import B2DecodeActual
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



theorem rowLevels.containsOrdinal (h : rowLevels V X (V.succ α) Y H)
    (o : V.Ordinal α) (a : V.isTrans X) (u : V.mem α X)
    (m : V.mem k α) : V.sub k (V.app H k) := by
  obtain ⟨B,z⟩ := V.cut (V.succ α) (V.env H)
    (fun s => ∃ y, V.atPair (s 1) (s 0) y ∧ ¬ V.sub (s 0) y) (by sets16410)
  change ∀ i, V.mem i B ↔ V.mem i (V.succ α) ∧ ∃ y, V.atPair H i y ∧ ¬ V.sub i y at z
  by_contra no
  obtain ⟨i,w,t⟩ := V.laws.foundation B (nonempty_set ((z _).mpr
    ⟨below_top m,_,(h.1.2 _ (below_top m)).2,no⟩))
  obtain ⟨it,y,b,q⟩ := (z _).mp w
  apply q
  intro x l
  have xa : V.mem x α := by
    rcases (V.mem_succ _ _).mp it with v|rfl
    · exact o.1 _ v _ l
    exact l
  have r := h.1.2 _ (below_top xa)
  refine (h.2 _ it _ (pair_domain h.1 b).2 b _ (a _ u _ xa)).mpr ⟨_,l,_,r.1,r.2,?_⟩
  intro i₁ e
  by_contra bad
  exact t _ l ((z _).mpr ⟨below_top xa,_,r.2,fun f => bad (f _ e)⟩)

end IU13B2.Dyadic.InternalTree.Loom
