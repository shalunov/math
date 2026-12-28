import ShuttleRelight
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

theorem rename_nodes (c : Collapse V H A U f forms) (a : V.mem X A)
    (l : V.mem L A) (k : V.mem K A) (m : Count V X) :
    Renames V X L K (V.app f X) (V.app f L) (V.app f K) f := by
  have z := c.hull.elements _ a m
  constructor
  · exact fun _ h => ⟨_,(c.reflects (z _ h) a).mpr h,(c.maps.1.2 _ (z _ h)).2⟩
  · intro y h
    obtain ⟨_,b,d,rfl⟩ := (c.graph.image a).mp h
    exact ⟨_,d,(c.maps.1.2 _ b).2⟩
  · exact fun _ _ _ _ _ _ p q => (map_at c.maps.1 p).symm.trans (map_at c.maps.1 q)
  · exact fun _ _ _ i j _ p q => c.injective _ _ (z _ i) (z _ j)
      ((map_at c.maps.1 p).trans (map_at c.maps.1 q).symm)
  · intro i j x y b d _ _ p q
    rw [←map_at c.maps.1 p,←map_at c.maps.1 q]
    exact (c.graph_entry l (z _ b) (z _ d)).symm
  intro i x n b _ d p
  rw [←map_at c.maps.1 p]
  have e := c.graph_entry k (z _ b) (c.hull.digits _ d)
  rw [c.digit d] at e
  exact e.symm

theorem collapsed_point (c : Collapse V H A U f forms) (h : V.mem u A)
    (a : constraints V D) (m : V.mem u D) (e : Inclusion V E)
    {t : E.obj} (r : E.mem t (C E)) :
    testPoint E (e.j u) t ↔ testPoint E (e.j (V.app f u)) t := by
  obtain ⟨X,L,K,i,_,_,rfl,w,b⟩ := a _ m
  obtain ⟨l,k⟩ := c.unpack h
  obtain ⟨x₀,l₀⟩ := c.unpack l
  obtain ⟨k₀,i₀⟩ := c.unpack k
  have v := (rename_nodes c x₀ l₀ k₀ b.1).up e
  have j := v.read ((e.mem _ _).mpr w) ((e.mem _ _).mpr ((c.reflects i₀ x₀).mpr w))
    ((e.graph _ _ _).mpr (c.maps.1.2 _ i₀).2) r
  unfold description at h ⊢
  rw [c.ordered h,c.ordered l,c.ordered k]
  simp only [e.ordered]
  exact (describe_point _ _ _ _ _ _).trans (j.trans (describe_point _ _ _ _ _ _).symm)

end IU13B2.Dyadic.InternalTree.Loom
