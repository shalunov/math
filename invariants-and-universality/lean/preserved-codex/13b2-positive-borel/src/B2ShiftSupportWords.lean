import B2ShiftIncluded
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

/-- Agreement on the literal support tuples as elements of the two
    transitive successors, including arbitrary internal finite length. -/
theorem highCopy.supportWords
    {a : localMove V δ W H κ ℓ θ R Y j (V.app W η)}
    {w : localMove V δ W Z' κ' ℓ' θ' R' Y' σ (V.app W η)}
    {b : localMove V δ W H κ ℓ θ R Y j w.T}
    (c : highCopy a w b τ) (big : Inaccessible V η) (ed : V.mem η δ) (ke : V.mem κ' η) (lk : V.mem ℓ κ')
    (cl : seedClosed V κ (V.app W η)) :
    ∀ s, V.mem s a.I → V.mem s a.T ∧ V.mem s b.T ∧ V.app τ s = V.app σ s := by
  obtain ⟨_,low,_,words⟩ := a.issue.literalSpan a.before a.after a.step.1 cl
  have o := (ord_mem w.issuer.h.1.1 w.issuer.kδ).1
  have h := a.issuer
  have wo := (ord_mem h.h.1.1 h.ellδ).1 _ h.kell _ h.ωκ
  have omega := (c.support _ wo).1
  have p := c.compare.elementary
  intro s si
  have u := low _ si
  obtain ⟨n,nw,m⟩ := words _ si
  have eq : V.app τ s = s := by
    apply V.laws.ext
    intro x
    rw [seed_images p a.after b.after u omega nw m]
    have fixed (i) (i₀ : V.mem i n) : V.app τ (V.app s i) = V.app s i :=
      (c.support _ (m.2 _ i₀).1).2.2.trans (w.issuer.fixed _ (o _ lk _ (m.2 _ i₀).1))
    constructor
    · rintro ⟨i,i₀,rfl⟩
      rw [fixed _ i₀]
      exact (m.2 _ i₀).2
    intro z
    obtain ⟨i,i₀,rfl⟩ := m.1 _ z
    exact ⟨i,i₀,by rw [fixed _ i₀]⟩
  have l := (a.inputAt w big ed ke lk).1.labels s si
  exact ⟨u,eq ▸ (p.1.2 _ u).1,eq.trans l.symm⟩

end IU13B2.Dyadic.InternalTree.Loom
