import B2IssuerNeighbors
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

variable (h : issuerNeighbors V L I J B D P T Z)
    (orig : OriginalTreeDiagram V L I J F)
    (fw : ∀ i j, V.atPair I i j → V.mem i j)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U)

include fw in
theorem issuerNeighbors.induct {s : Nat → V.obj} {C : (Nat → V.obj) → Prop}
    (defC : V.D C) (i : V.obj) (ib : V.mem i B)
    (step : ∀ j, V.mem j B → (∀ k, V.mem k B → V.atPair I k j → C (push k s)) → C (push j s)) :
    C (push i s) := by
  obtain ⟨R,r⟩ := V.cut B s (fun y => ¬ C y) (by exact ZFCModel.D.neg defC)
  by_contra fail
  obtain ⟨j,jr,m⟩ := V.laws.foundation _ (nonempty_set ((r _).mpr ⟨ib,fail⟩))
  obtain ⟨b,n⟩ := (r _).mp jr
  exact n (step _ b fun k z a => Classical.byContradiction fun q =>
    m _ (fw _ _ a) ((r _).mpr ⟨z,q⟩))

include h fw tr in
theorem issuerNeighbors.reach (ib : V.mem i B) : TreeStep V I V.empty i := by
  refine issuerNeighbors.induct fw (s := push V.empty (V.env I))
    (C := fun s => s 1 = s 0 ∨ V.atPair (s 2) (s 1) (s 0)) (by sets16410) i ib ?_
  intro j jb prev
  by_cases e : j = V.empty
  · exact Or.inl e.symm
  obtain ⟨k,f,a,w,_⟩ := h.pred _ jb e
  have z : TreeStep V I V.empty k := prev _ w.fromStage w.advances
  exact Or.inr (z.elim (fun l => l.symm ▸ w.advances) (fun t => tr _ _ _ t w.advances))

include h fw lm in
theorem issuerNeighbors.sameTarget (ib : V.mem i B) :
    V.app (V.app P i) (V.app L i) = V.app (V.app P V.empty) (V.app L V.empty) := by
  let y := V.app (V.app P V.empty) (V.app L V.empty)
  have v (k : V.obj) (kb : V.mem k B) :
      (∃ p u, V.atPair P k p ∧ V.atPair L k u ∧ V.atPair p u y) ↔
        V.app (V.app P k) (V.app L k) = y := by
    obtain ⟨j,f,a,w⟩ := h.next _ kb
    constructor
    · rintro ⟨p,u,q,z,m⟩
      rw [← map_at h.labels q,← map_at lm z,w.label] at m
      rw [w.label]
      exact map_at a.issuer.el.1 m
    intro eq
    exact ⟨_,_,(h.labels.2 _ kb).2,(lm.2 _ (h.times _ kb)).2,eq ▸ w.labelsAt.1⟩
  apply (v i ib).mp
  refine issuerNeighbors.induct fw (s := push P (push L (V.env y))) (C := fun s =>
    ∃ p u, V.atPair (s 1) (s 0) p ∧ V.atPair (s 2) (s 0) u ∧ V.atPair p u (s 3)) (by sets16410) i ib ?_
  intro j jb prev
  apply (v _ jb).mpr
  by_cases e : j = V.empty
  · subst j
    rfl
  obtain ⟨k,f,a,w,_,_,d,_⟩ := h.pred _ jb e
  exact d.trans (by rw [← w.label]; exact (v _ w.fromStage).mp (prev _ w.fromStage w.advances))


end IU13B2.Dyadic.InternalTree.Loom
