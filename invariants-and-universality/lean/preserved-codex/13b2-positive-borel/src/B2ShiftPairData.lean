import B2ShiftRepresentative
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

/-- Independent maps on the two inputs. The tests are on the old
    predecessor and the support, before any map on the quotient. -/
structure pairInput (a : localMove V δ W H κ ℓ θ R Y j A) (B π σ : V.obj) : Prop where
  pre : Elementary V A B π
  target : V.isTrans B
  low : ∀ C, V.sub C a.K → V.mem C A ∧ V.app π C = C ∧ ∀ x, V.mem x C → V.app π x = x
  functions : ∀ C g, V.sub C a.K → V.Map g C A → V.mem g A
  labels : ∀ s, V.mem s a.I → V.app σ s = s

theorem localMove.inputAt (a : localMove V δ W H κ ℓ θ R Y j (V.app W η))
    (w : localMove V δ W Z' κ' ℓ' θ' R' Y' σ (V.app W η))
    (e : Inaccessible V η) (ed : V.mem η δ) (ke : V.mem κ' η) (lk : V.mem ℓ κ') :
    pairInput a w.T w.f σ ∧ V.app σ a.I = a.I ∧ V.app σ a.K = a.K ∧
      V.app σ a.E₁ = a.E₁ ∧ V.app σ a.E₂ = a.E₂ := by
  have h := w.issuer
  have big : Inaccessible V κ' := w.issue.inaccessible
  have good := w.separateFix ed ke
  obtain ⟨D,v⟩ := h.v.restrict h.h.1.1 h.kδ
  obtain ⟨k,i,r,t⟩ := a.lowTables v big lk
  have eq := h.v.agree v h.h.1.1 (below_top h.kδ) (at_top _ _)
  rw [← eq] at k i r t
  have sub := h.v.mono h.h.1.1 (below_top ed) ke
  have old C (u : V.sub C a.K) : V.mem C (V.app W κ') := by
    rw [eq] at k ⊢
    exact rank_subset_mem v k u
  refine ⟨⟨w.step,w.after,?_,?_,fun s is₁ =>
    (good _ (h.v.trans h.h.1.1 (below_top h.kδ) _ i _ is₁)).2⟩,
    (good _ i).2,(good _ k).2,(good _ r).2,(good _ t).2⟩
  · intro C u
    have p := old _ u
    exact ⟨sub _ p,(good _ p).1,fun _ m =>
      (good _ (h.v.trans h.h.1.1 (below_top h.kδ) _ p _ m)).1⟩
  intro C g u m
  have p := sub _ (old _ u)
  obtain ⟨L,v'⟩ := h.v.restrict h.h.1.1 ed
  rw [h.v.agree v' h.h.1.1 (below_top ed) (at_top _ _)] at p m ⊢
  obtain ⟨S',z,y⟩ := rank_image_closed e v' p m
  exact rank_map_mem e v' p z (f := g) ⟨m.1,fun x u₀ =>
    ⟨(y _).mpr ⟨x,u₀,(m.2 _ u₀).2⟩,(m.2 _ u₀).2⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
