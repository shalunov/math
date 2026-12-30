import B2IssuerChain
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

include h orig fw in
theorem issuerNeighbors.commutes (vb : V.mem v B) (ib : V.mem i B)
    (vi : TreeStep V I v i) (g : StageArrow V J v i f) (ax : V.mem x (V.app L v)) :
    V.app (V.app P i) (V.app f x) = V.app (V.app P v) x := by
  let y := V.app (V.app P v) x
  have eq (k : V.obj) (kb : V.mem k B) (t : TreeStep V I v k)
      {r : V.obj} (gr : StageArrow V J v k r) :
      (∃ p u w, V.atPair P k p ∧ StageArrow V J v k u ∧ V.atPair u x w ∧ V.atPair p w y) ↔
        V.app (V.app P k) (V.app r x) = y := by
    obtain ⟨j,f,a,w⟩ := h.next _ kb
    have m := (orig.admissible _ _ _ (h.times _ vb) (h.times _ kb) t gr).1
    constructor
    · rintro ⟨p,u,z,np,nu,nz,ny⟩
      rw [orig.unique _ _ _ _ nu gr] at nz
      rw [← map_at h.labels np,← map_at m nz,w.label] at ny
      rw [w.label]
      exact map_at a.issuer.el.1 ny
    intro r'
    exact ⟨_,_,_,(h.labels.2 _ kb).2,gr,(m.2 _ ax).2,r' ▸ w.labelsAt.2 _ (m.2 _ ax).1⟩
  apply (eq _ ib vi g).mp
  let s := push v (push I (push P (push J (push x (V.env y)))))
  suffices o : TreeStep V I v i →
      ∃ p u w, V.atPair P i p ∧ StageArrow V J v i u ∧ V.atPair u x w ∧ V.atPair p w y from o vi
  refine issuerNeighbors.induct fw (s := s) (C := fun s => TreeStep V (s 2) (s 1) (s 0) →
    ∃ p u w, V.atPair (s 3) (s 0) p ∧ StageArrow V (s 4) (s 1) (s 0) u ∧
      V.atPair u (s 5) w ∧ V.atPair p w (s 6)) (by unfold StageArrow TreeStep; sets16410) i ib ?_
  intro j jb prev m
  change TreeStep V I v j at m
  obtain ⟨z,zr⟩ := orig.arrow _ _ (h.times _ vb) (h.times _ jb) m
  apply (eq _ jb m zr).mpr
  rcases m with rfl|lt
  · rw [diagonal_arrow_fixed orig (h.times _ vb) zr ax]
  have j₀ : j ≠ V.empty := fun e => V.laws.empty_spec _ (e ▸ fw _ _ lt)
  obtain ⟨k,u,a,ar,_,imm,_,p⟩ := h.pred _ jb j₀
  have vk := imm v vb lt
  obtain ⟨r,rv⟩ := orig.arrow _ _ (h.times _ vb) (h.times _ ar.fromStage) vk
  have rx := ((orig.admissible _ _ _ (h.times _ vb) (h.times _ ar.fromStage) vk rv).1.2 _ ax).1
  rw [orig.cocycle _ _ _ _ _ _ (h.times _ vb) (h.times _ ar.fromStage) (h.times _ jb)
    vk (.inr ar.advances) rv ar.short zr _ ax,p _ rx,← ar.label]
  exact (eq _ ar.fromStage vk rv).mp (prev _ ar.fromStage ar.advances vk)


end IU13B2.Dyadic.InternalTree.Loom
