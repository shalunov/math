import B2OrdinaryLeast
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


theorem firstRegular.sequence (o : V.Ordinal a)
    (h : relativeHistory V (firstRegular V a) (V.succ a) F)
    (r : V.atPair F (V.succ a) x) :
    V.Cofinality x x ∧ V.mem a x ∧ ∃ g, hasRegularScale V a x g := by
  have u := h.increases (ordinal_succ_native o) firstRegular.up
  obtain ⟨_,_,rfl,m,t⟩ := h
  have hi := (t _ _ r).1 _ _ (at_top _ _) rfl (m.2 _ (below_top (at_top _ _))).2
  refine ⟨hi.1.2.2,hi.1.1,?_⟩
  have next {i j} (v : V.Ordinal j) (e : V.mem i j) : V.mem (V.succ i) (V.succ j) := by
    rcases ord_trichotomy_native (ordinal_succ_native (ord_mem v e)) v with q|q|q
    · exact (V.mem_succ _ _).mpr (.inr q)
    · exact below_top q
    rcases (V.mem_succ _ _).mp q with l|rfl
    · exact (IU16410.not_self V _ (v.1 _ e _ l)).elim
    exact (IU16410.not_self V _ e).elim
  obtain ⟨R,l⟩ := V.relate a x (V.env F)
    (fun s => ∃ k, k = V.succ (s 0) ∧ V.atPair (s 2) k (s 1)) (by sets16410)
  change V.Rel a x R (fun i z => ∃ k, k = V.succ i ∧ V.atPair F k z) at l
  obtain ⟨g,y,e⟩ := select l (by
    intro i w
    have k := next o w
    have b := (m.2 _ (below_top k)).2
    exact ⟨_,(u _ (at_top _ _) _ r).2 _ _ k b,_,rfl,b⟩)
  have eq i z (s₁ : V.atPair g i z) : V.atPair F (V.succ i) z := by
    obtain ⟨_,rfl,d₀⟩ := e i (pair_domain y s₁).1
    rwa [map_at y s₁] at d₀
  refine ⟨g,y,?_,?_⟩
  · intro i z d j w b p
    have jm := (pair_domain y b).1
    exact (u _ (below_top (next o jm)) _ (eq _ _ b)).2 _ _
      (next (ord_mem o jm) p) (eq _ _ d)
  intro i z b
  have iw := (pair_domain y b).1
  have f₀ := (t _ _ (eq _ _ b)).1 _ _ (at_top _ _) rfl
    (m.2 _ (below_top (below_top iw))).2
  exact ⟨f₀.1.1,f₀.1.2.2⟩

end IU13B2.Dyadic.InternalTree.Loom
