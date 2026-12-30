import B2InheritedSections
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}

theorem rankSystem.search (h : rankSystem V π F d J K) (s : V.sub V.omegaOne κ) :
    sectionSearch V π K d x y ↔ rankReads V π K J κ x y := by
  obtain ⟨_,w,m,l,e,t⟩ := h
  constructor
  · rintro ⟨a,X,ar,i,o,b⟩
    obtain ⟨f,fm,r⟩ := encode_section_rank w m l (t _ _ o) o.real b s
    exact ⟨a,X,f,ar,i,o,fm,(e.ranks o.real).mpr r⟩
  rintro ⟨a,X,f,ar,i,o,fm,r⟩
  exact ⟨a,X,ar,i,o,((e.ranks o.real).mp r).reject w m fm⟩

def boundsFirst (ι : Inclusion V N₀) :=
  ∃ k, V.Ordinal k ∧ N₀.sub N₀.omegaOne (ι.j k)

theorem boundsFirst.upper (q : boundsFirst ι) :
    ∃ κ, V.sub V.omegaOne κ ∧ N₀.sub N₀.omegaOne (ι.j κ) := by
  obtain ⟨k,o,m⟩ := q
  rcases ord_compare o V.laws.omegaOne_spec.1.1 with d|d
  · exact ⟨_,d,m⟩
  exact ⟨V.omegaOne,fun _ h => h,fun _ h => (rank_subset ι).mpr
    (V.laws.omegaOne_spec.1.1.1 _ d) _ (m _ h)⟩

theorem forcing_bounds_first (M : Presentation O) (g : Generic O S) :
    boundsFirst (checkInclusion M g) := by
  obtain ⟨κ,o,_,m⟩ := uniform_rank_height M
  exact ⟨κ,o,m g⟩

theorem markedSection.invariant (h : markedSection V π d K) (ι : Inclusion V N₀)
    (η : Inclusion N₀ W₁) (s : boundsFirst η) {x y : N₀.obj}
    (rx : real N₀ x) (ry : real N₀ y) :
    sectionSearch W₁ (η.j (ι.j π)) (η.j (ι.j K)) (η.j (ι.j d)) (η.j x) (η.j y) ↔
      sectionSearch N₀ (ι.j π) (ι.j K) (ι.j d) x y := by
  obtain ⟨F,J,r,t⟩ := h.system ι
  obtain ⟨κ,u,v⟩ := s.upper
  obtain ⟨γ,A,D,_,b⟩ := letterBank.ordinal (u _ N₀.laws.omegaOne_spec.2.1)
  obtain ⟨T,p⟩ := rankTree.make N₀ (ι.j π) γ κ (ι.j K) (ι.j J) A D
  rw [(t η).search v,r.search u,← p.receiving η r.1 b (real_image η rx) (real_image η ry),
    ← p.projection r.1 b rx ry]
  exact ordinalProjection.absolute η rx ry

end IU13B2.Dyadic.InternalTree.Loom
