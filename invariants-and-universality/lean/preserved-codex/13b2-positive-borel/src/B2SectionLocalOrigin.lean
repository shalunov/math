import B2SectionLocalSupport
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


def codedChoice (V : ZFCModel.{0}) (P Q U H y : V.obj) :=
  (∃ a, V.mem a P ∧ V.atPair U a y) ∨
    ∃ a, V.mem a P ∧ ∃ b, V.mem b Q ∧ branchValue V U H a b y

variable {C C' B' N' J' K' η' μ' ω' Z₃ W₀ : V.obj}
variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
variable (st : readingStop V W₀ Q D R W I J k m j X Y u v₀ c e)
variable (n₀ : n = V.succ m)
variable (sp : localSpan V X Y (V.app D m) (V.app j (V.app D k)) c e j C B N μ ℓ J' K η b A' T' p i' F')
include s₃ st sp in
theorem stagePreparation.localOrigin
    (d : NominalSpan V (V.app D k) (V.app j (V.app D k)) j (V.app e J'))
    (a₀' : V.mem (V.app e J') A)
    (fx : ∀ a, V.mem a (V.app Q k) → V.app i' a = a)
    (cl : clipGraph V (V.app Q m) Z₀ v₀ W') (lb : V.sub J' Z₀)
    (w : V.mem y A) (z : V.mem y (V.app j (V.app D k))) :
    ∃ u', V.mem u' T' ∧ V.app F' u' = y ∧
      codedChoice V (V.app Q k) (V.app Q m) (V.app i' u) W' u' := by
  have h := s₃.collapsed.copy.placed
  have kw := st.earlier
  have nw := V.laws.infinity.1.2 _ st.index
  have a := h.tree.diagram.admissible _ _ _ kw nw (.inr st.pred.1) st.arrow
  have t := h.tree.diagram.ranks _ kw
  obtain ⟨g,ga,gd,r⟩ := h.hull.selectedRow h.choice (s₃.member kw).1 a₀'
    (h.issued kw nw st.arrow) a.1 (t _ (s₃.full.2 _ kw).1) d w z
  have t₁ := st.first
  have t₂ := st.second
  have h₀ := sp.span
  obtain ⟨m₁,j₁⟩ := s₃.pulled kw t₁ ga gd
  have q₁ := (s₃.touch kw ga).mpr gd
  have q₂ := (h₀.forward.readPair t₁.graph.inside.1 (t₁.graph.target _ t₁.graph.small.1 _ q₁)
    m₁).mpr (t₁.graph.arrow.1.2 _ q₁).2
  rw [fx _ q₁] at q₂
  have eq := sp.equation _ m₁
  rw [j₁] at eq
  have m₀ := (h₀.forward.map.2 _ m₁).1
  have g₀ := (h₀.arrows _ m₁).trans eq
  rcases r with r|⟨l,la,ls,r,pr⟩
  · exact ⟨_,m₀,g₀.trans r,.inl ⟨_,q₁,q₂⟩⟩
  have b₀ := sp.record.labels
  have ld := t₂.full _ (t₂.lift.1.2 _ b₀).1 _ ls
  obtain ⟨m₂,y₂⟩ := s₃.pulled st.index t₂ la ld
  have l₀ := (t₂.lift.mem_iff m₂ b₀).mp (by rwa [y₂])
  have g₂ := sp.record.core
  obtain ⟨u₀,z₀⟩ := sp.after _ (g₂.target _ (g₂.graph.2 _ g₂.domain).1 _ (g₂.cover _ l₀))
  have q₃ := (s₃.touch st.index la).mpr ld
  have q₄ := cl.2 _ q₃ _ (lb _ l₀) (t₂.graph.arrow.1.2 _ q₃).2
  have hit := (h₀.contains m₁ l₀ (by rw [eq,y₂]; exact r) (by rw [eq,y₂]; exact pr)).1
  have ym := (h₀.collapse.map.2 _ hit).1
  have hy := h₀.read _ hit
  refine ⟨_,ym,hy,.inr ⟨_,q₁,_,q₃,_,q₂,_,q₄,?_⟩⟩
  apply h₀.returnMap.takeValue m₀ u₀ ym
  · rwa [g₀,z₀,y₂,hy]
  rwa [g₀,z₀,y₂,hy]

end IU13B2.Dyadic.InternalTree.Loom
