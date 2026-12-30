import B2SampleHeight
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
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}

theorem wordAt.window (ι : Inclusion V N₀) {u : N₀.obj}
    (l : wordAt V γ (sectionLevels V T x y) i w) (m : MatchesWord N₀ u (ι.j y) (ι.j i)) :
    wordAt N₀ (ι.j γ) (sectionLevels N₀ (ι.j T) (ι.j x) u) (ι.j i) (ι.j w) := by
  have k := (rank_nat ι).mpr l.1
  refine ⟨k,?_,lift_map ι l.2.2⟩
  have same : MatchesWord N₀ (ι.j x) (ι.j x) (ι.j i) := fun _ _ => Iff.rfl
  rw [sameWindow _ k same m,levelImage ι _ _ _ l.1]
  exact (ι.mem _ _).mpr l.2.1

theorem testFamily.fall [Countable V.obj] (u : testFamily M p Y b H)
    (h : realizesPrefixes M b H y) (l : strictLink V γ (sectionLevels V T x y) w v)
    (d : V.mem r₁ H) (e : V.mem r₂ H)
    (c : settles M γ T (oldLabel M x) b r₁ w α)
    (k : settles M γ T (oldLabel M x) b r₂ v β) : V.mem β α := by
  obtain ⟨i,j,z,z',a₀,v₀⟩ := l
  obtain ⟨q,a,f₀,s₁⟩ := u.pins _ z'.1
  obtain ⟨r,r₀,u₁,u₂⟩ := u.directed _ _ d e
  obtain ⟨s',_,l₁,l₂⟩ := u.directed _ _ r₀ f₀
  obtain ⟨_,g,t⟩ := generate O l₁.1
  let ι := checkInclusion M g
  have yh := h.window g f₀ z'.1 s₁ (g.weaker _ t _ l₂)
  have jk := (rank_nat ι).mpr z'.1
  have ij := (ι.mem _ _).mpr a₀
  have yi := InternalTree.shrink yh (((ord_mem (extension M g).omega_ord jk).1 _ ij))
  have first := (settles.truth M g).mpr ⟨_,t,c.down (l₁.trans u₁)⟩
  have second := (settles.truth M g).mpr ⟨_,t,k.down (l₁.trans u₂)⟩
  rw [oldLabel.value] at first second
  exact (ι.mem _ _).mp (first.drop (linkedAt.level.mpr
    ⟨_,_,z.window ι yi,z'.window ι yh,ij,(rank_subset ι).mpr v₀⟩) second)

theorem wordAt.prefix (fm : V.Map f V.omega γ)
    (t : ∀ i, V.mem i V.omega → ∃ w, wordAt V γ T i w ∧ V.sub w f)
    (k : V.mem i V.omega) (m : V.Map w i γ) (s₁ : V.sub w f) : wordAt V γ T i w := by
  obtain ⟨a,u,v⟩ := t _ k
  have same : w = a := by
    apply V.laws.ext
    intro z
    constructor
    · intro h
      obtain ⟨j,e,rfl⟩ := m.1 _ h
      have ea := (u.2.2.2 _ e).2
      rw [← map_at fm (show V.atPair f j (V.app w j) from s₁ _ h),
        map_at fm (show V.atPair f j (V.app a j) from v _ ea)]
      exact ea
    intro h
    obtain ⟨j,e,rfl⟩ := u.2.2.1 _ h
    have ew := (m.2 _ e).2
    rw [← map_at fm (show V.atPair f j (V.app a j) from v _ h),
      map_at fm (show V.atPair f j (V.app w j) from s₁ _ ew)]
    exact ew
  exact same.symm ▸ u

end IU13B2.Dyadic.InternalTree.Loom
