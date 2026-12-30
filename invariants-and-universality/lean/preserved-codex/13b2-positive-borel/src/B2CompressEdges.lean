import B2CompressTags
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



def compressedEdge (V : ZFCModel.{0}) (A j β p q : V.obj) :=
  (V.mem p (V.succ β) ∧ V.mem q p) ∨
  ∃ x, V.mem x A ∧ p = diagramTag V (V.app j x) ∧
    (q = V.succ (V.app j x) ∨
      ∃ y, V.mem y A ∧ V.mem y x ∧ q = diagramTag V (V.app j y))

def codedMark (V : ZFCModel.{0}) (j x p k : V.obj) :=
  ∃ i, V.atPair j x i ∧ (∀ u, V.mem u k ↔ V.mem u i ∨ u = i) ∧ p = V.pair k k

theorem codedMark.out (m : V.Map j A β) (h : codedMark V j x p k) :
    p = diagramTag V (V.app j x) ∧ k = V.succ (V.app j x) := by
  obtain ⟨i,t,b,e⟩ := h
  have l := V.laws.ext _ (V.succ i) fun z => (b z).trans (V.mem_succ i z).symm
  rw [map_at m t,e,l]
  exact ⟨rfl,rfl⟩

theorem codedMark.make (m : V.Map j A β) (a : V.mem x A) :
    codedMark V j x (diagramTag V (V.app j x)) (V.succ (V.app j x)) :=
  ⟨_,(m.2 _ a).2,V.mem_succ _,rfl⟩

theorem compressedEdge.graph (m : V.Map j A β) (T : V.obj) :
    ∃ E, V.Rel T T E (compressedEdge V A j β) := by
  obtain ⟨E,b,c⟩ := V.relate T T (push A (push j (V.env (V.succ β)))) (fun s =>
    (V.mem (s 0) (s 4) ∧ V.mem (s 1) (s 0)) ∨
    ∃ x k, V.mem x (s 2) ∧ codedMark V (s 3) x (s 0) k ∧
      (s 1 = k ∨ ∃ y u, V.mem y (s 2) ∧ V.mem y x ∧ codedMark V (s 3) y (s 1) u))
        (by unfold codedMark; int16410)
  refine ⟨E,b,fun p q i l => (c _ _ i l).trans (or_congr Iff.rfl ?_)⟩
  change (∃ x k, V.mem x A ∧ codedMark V j x p k ∧
    (q = k ∨ ∃ y u, V.mem y A ∧ V.mem y x ∧ codedMark V j y q u)) ↔ _
  constructor
  · rintro ⟨x,k,a,z,rfl|⟨y,u,b',l',d⟩⟩
    · exact ⟨_,a,(z.out m).1,.inl (z.out m).2⟩
    exact ⟨_,a,(z.out m).1,.inr ⟨_,b',l',(d.out m).1⟩⟩
  rintro ⟨x,a,rfl,rfl|⟨y,b',l',rfl⟩⟩
  · exact ⟨_,_,a,codedMark.make m a,.inl rfl⟩
  exact ⟨_,_,a,codedMark.make m a,.inr ⟨_,_,b',l',codedMark.make m b'⟩⟩

theorem compressedEdge.ordinal (o : V.Ordinal β) (m : V.mem p (V.succ β)) :
    compressedEdge V A j β p q ↔ V.mem q p := by
  refine ⟨?_,fun h => Or.inl ⟨m,h⟩⟩
  rintro (⟨_,h⟩|⟨x,_,e,_⟩)
  · exact h
  exact (diagramTag.bad _ _ (e ▸ ord_mem (sharp_succ_ordinal o) m)).elim

theorem compressedEdge.node (o : V.Ordinal β) (m : V.Map j A β)
    (h : V.InjOn j A) (a : V.mem x A) :
    compressedEdge V A j β (diagramTag V (V.app j x)) q ↔
    q = V.succ (V.app j x) ∨ ∃ y, V.mem y A ∧ V.mem y x ∧ q = diagramTag V (V.app j y) := by
  refine ⟨?_,fun k => Or.inr ⟨_,a,rfl,k⟩⟩
  rintro (⟨u,_⟩|⟨y,b,e,k⟩)
  · exact (diagramTag.bad _ _ (ord_mem (sharp_succ_ordinal o) u)).elim
  have l := diagramTag.only.mp (show V.mem (V.succ (V.app j x)) (diagramTag V (V.app j y)) by
    rw [← e]; exact diagramTag.only.mpr rfl)
  obtain rfl := h _ _ a b (diagramTag.strict o (m.2 _ a).1 (m.2 _ b).1 l)
  exact k


end IU13B2.Dyadic.InternalTree.Loom
