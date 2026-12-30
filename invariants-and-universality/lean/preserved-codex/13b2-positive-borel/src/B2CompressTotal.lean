import B2CompressEdges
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



theorem diagramTag.bound (o : V.Ordinal β) (u : V.mem i β) :
    V.mem (V.succ i) (V.succ β) :=
  (V.laws.power_spec _ _).mp (diagramTag.inside o u) _ (diagramTag.only.mpr rfl)

theorem compressedEdge.total (o : V.Ordinal β) (m : V.Map j A β) (h : V.InjOn j A)
    (t : V.power (V.succ β) = T)
    (r : V.Rel T T E (compressedEdge V A j β))
    (add : ∀ p, V.mem p T → ¬ V.mem p D → (∀ q, V.mem q T → V.atPair E p q → V.mem q D) → False) :
    V.sub T D := by
  subst T
  have z := sharp_succ_ordinal o
  have on : V.sub (V.succ β) (V.power (V.succ β)) :=
    fun _ u => (V.laws.power_spec _ _).mpr (z.1 _ u)
  have ord : V.sub (V.succ β) D := by
    obtain ⟨B,b⟩ := V.cut (V.succ β) (V.env D) (fun s => ¬V.mem (s 0) (s 1)) (by int16410)
    change ∀ i, V.mem i B ↔ V.mem i (V.succ β) ∧ ¬ V.mem i D at b
    intro i a
    by_contra k
    obtain ⟨p,u,l⟩ := V.laws.foundation _ (nonempty_set ((b _).mpr ⟨a,k⟩))
    obtain ⟨v,w⟩ := (b _).mp u
    apply add _ (on _ v) w
    intro q d e
    have g := (compressedEdge.ordinal o v).mp ((r.2 _ _ (on _ v) d).mp e)
    exact Classical.byContradiction fun n => l _ g ((b _).mpr ⟨z.1 _ v _ g,n⟩)
  have tags : ∀ x, V.mem x A → V.mem (diagramTag V (V.app j x)) D := by
    obtain ⟨B,b⟩ := V.cut A (push j (V.env D))
      (fun s => ∃ p k, codedMark V (s 1) (s 0) p k ∧ ¬V.mem p (s 2))
      (by unfold codedMark; int16410)
    change ∀ i, V.mem i B ↔ V.mem i A ∧ ∃ p k, codedMark V j i p k ∧ ¬ V.mem p D at b
    intro i a
    by_contra k
    obtain ⟨p,u,l⟩ := V.laws.foundation _ (nonempty_set
      ((b _).mpr ⟨a,_,_,codedMark.make m a,k⟩))
    obtain ⟨v,tag,w,g,n⟩ := (b _).mp u
    rw [(g.out m).1] at n
    have b' := diagramTag.inside o (m.2 _ v).1
    apply add _ b' n
    intro q d e
    rcases (compressedEdge.node o m h v).mp ((r.2 _ _ b' d).mp e) with rfl|⟨y,ay,pay,rfl⟩
    · exact ord _ (diagramTag.bound o (m.2 _ v).1)
    exact Classical.byContradiction fun no =>
      l _ pay ((b _).mpr ⟨ay,_,_,codedMark.make m ay,no⟩)
  intro p a
  by_contra k
  apply add _ a k
  intro q d e
  rcases (r.2 _ _ a d).mp e with ⟨l,_⟩|⟨x,y,l,_⟩
  · exact (k (ord _ l)).elim
  exact (k (l.symm ▸ tags x y)).elim


end IU13B2.Dyadic.InternalTree.Loom
