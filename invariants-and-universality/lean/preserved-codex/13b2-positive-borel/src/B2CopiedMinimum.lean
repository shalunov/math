import B2RootDistribution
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
variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

/-- Minimize the copied label over the *set* of all copy positions
    at retained stages. The ordinal relation between the stages is
    not required to be linear, nor is a branch used here. -/
theorem minimumCopied (g : OriginalTreeDiagram V L I J F)
    (lm : V.Map L V.omega U) (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) A)
    (k : V.Map K B Y) (b : ∀ i, V.mem i B → V.mem (V.app K i) (V.app L i))
    (n : V.mem i B) (r : CopyPosition V L I J π Q i c) :
    ∃ j p, V.mem j B ∧ CopyPosition V L I J π Q j p ∧
      ∀ t f, V.mem t B → CopyPosition V L I J π Q t f →
        ¬ V.mem (V.app f (V.app K t)) (V.app p (V.app K j)) := by
  obtain ⟨D,_,d,_⟩ := actual_elementary_copy_positions (π := π) (Q := Q) g lm bd
  obtain ⟨R,q⟩ := V.cut Q (push D (push K (V.env B)))
    (fun s => ∃ i f x a, V.mem x (s 1) ∧ x = V.ordered i f ∧ V.mem i (s 3) ∧
      V.atPair (s 2) i a ∧ V.atPair f a (s 0)) (by sets16410)
  change ∀ z, V.mem z R ↔ V.mem z Q ∧ ∃ i f x a, V.mem x D ∧ x = V.ordered i f ∧
    V.mem i B ∧ V.atPair K i a ∧ V.atPair f a z at q
  have insert i f (h : V.mem i B) (w : CopyPosition V L I J π Q i f) :
      V.mem (V.app f (V.app K i)) R := by
    have y := w.2.2.1.1.2 _ (b _ h)
    exact (q _).mpr ⟨y.1,i,f,_,_,(d _).mpr ⟨i,f,rfl,w⟩,rfl,h,(k.2 _ h).2,y.2⟩
  obtain ⟨x,h,v⟩ := V.laws.foundation R (nonempty_set (insert _ _ n r))
  obtain ⟨_,j,p,_,a,m,rfl,l,e,u⟩ := (q _).mp h
  obtain ⟨_,_,t,w⟩ := (d _).mp m
  obtain ⟨rfl,rfl⟩ := ordered_inj t
  refine ⟨j,p,l,w,?_⟩
  rw [map_at k e,map_at w.2.2.1.1 u]
  exact fun t f i b a => v _ a (insert _ _ i b)


end IU13B2.Dyadic.InternalTree.Loom
