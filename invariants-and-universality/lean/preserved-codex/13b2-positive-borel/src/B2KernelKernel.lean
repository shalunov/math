import B2KernelCongruence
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



theorem rankedRoster.kernel (h : rankedRoster V A I K E F W R α r T p)
    (c : traceCongruence V W F) (u : V.mem x W) (v : V.mem y W)
    (e : V.app p x = V.app p y) (w : V.mem z W) :
    V.atPair R x z ↔ V.atPair R y z := by
  have m := h.collapse.2.1.map
  obtain ⟨D,d⟩ := V.cut W (push W (push R (V.env p))) (fun s =>
    ∃ y z b, V.mem y (s 1) ∧ V.mem z (s 1) ∧ V.atPair (s 3) (s 0) b ∧
      V.atPair (s 3) y b ∧ ¬ (V.atPair (s 2) (s 0) z ↔ V.atPair (s 2) y z))
      (by int16410)
  change ∀ i, V.mem i D ↔ V.mem i W ∧ ∃ y z b, V.mem y W ∧ V.mem z W ∧
    V.atPair p i b ∧ V.atPair p y b ∧ ¬ (V.atPair R i z ↔ V.atPair R y z) at d
  have bad {i j k} (a : V.mem i W) (b : V.mem j W) (g : V.mem k W)
      (t : V.app p i = V.app p j) (l : ¬(V.atPair R i k ↔ V.atPair R j k)) :
      V.mem i D := (d _).mpr ⟨a,_,_,_,b,g,(m.2 _ a).2,by rw [t]; exact (m.2 _ b).2,l⟩
  by_contra n
  obtain ⟨i,s',mn⟩ := h.founded _ (fun _ r => ((d _).mp r).1) ⟨_,bad u v w e n⟩
  obtain ⟨a,j,k,b,g,t,f₁,f₂,no⟩ := (d _).mp s'
  have eq := (map_at m f₁).trans (map_at m f₂).symm
  have agree {x' y'} (b₁ : V.mem x' W) (b₂ : V.mem y' W) (b₃ : V.atPair R x' i)
      (b₄ : V.app p x' = V.app p y') (z' : V.obj) (l : V.mem z' W) :
      V.atPair R x' z' ↔ V.atPair R y' z' :=
    Classical.byContradiction fun r' => mn _ (bad b₁ b₂ l b₄ r') b₃
  apply no
  rw [h.edges.2 _ _ a t,h.edges.2 _ _ g t]
  apply c _ _ a g _ _ t
  intro q q'
  constructor
  · intro b'
    have d₁ := (h.edges.2 _ _ q' a).mpr b'
    have d₂ := (h.equation a _).mpr ⟨_,q',b',rfl⟩
    rw [eq] at d₂
    obtain ⟨s,l,f',e'⟩ := (h.equation g _).mp d₂
    exact (h.edges.2 _ _ q' g).mp ((agree q' l d₁ e'.symm _ g).mpr
      ((h.edges.2 _ _ l g).mpr f'))
  intro b'
  have d₂ := (h.equation g _).mpr ⟨_,q',b',rfl⟩
  rw [← eq] at d₂
  obtain ⟨s,l,f',e'⟩ := (h.equation a _).mp d₂
  have d₁ := (h.edges.2 _ _ l a).mpr f'
  exact (h.edges.2 _ _ q' a).mp ((agree l q' d₁ e' _ a).mp d₁)


end IU13B2.Dyadic.InternalTree.Loom
