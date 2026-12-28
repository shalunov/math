import IU13BGapReflect

namespace IU13B1.Gap
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}

open IU13B1.Prior


/- The ordered-pair expansion from Bound, now for Fragment.Sat in arbitrary
   transitive hull universes, with bounded quantification on both sides. -/
theorem pairLocal (k i j : Nat) : Local (fun M s => s k = M.pair (s i) (s j)) := by
  have a : Local (fun M s => M.mem (s i) (s k) ∧ M.mem (s j) (s k) ∧
      ∀ t, M.mem t (s k) → t = s i ∨ t = s j) := by
    apply both (atom i k)
    apply both (atom j k)
    apply each
    exact either (same 0 (i+1)) (same 0 (j+1))
  apply switch a
  intro M s
  constructor
  · rintro ⟨l,r,z⟩
    exact M.laws.ext _ _ fun x => (Iff.intro (z x)
      (fun h => h.elim (fun e => e.symm ▸ l) (fun e => e.symm ▸ r))).trans
        (M.laws.pair_spec _ _ _).symm
  intro e
  rw [e]
  exact ⟨(M.laws.pair_spec _ _ _).mpr (.inl rfl),
    (M.laws.pair_spec _ _ _).mpr (.inr rfl),fun _ => (M.laws.pair_spec _ _ _).mp⟩

theorem orderLocal (k i j : Nat) : Local (fun M s => s k = M.ordered (s i) (s j)) := by
  have a : Local (fun M s => ∃ u, M.mem u (s k) ∧ ∃ v, M.mem v (s k) ∧
      u = M.pair (s i) (s i) ∧ v = M.pair (s i) (s j) ∧ s k = M.pair u v) := by
    apply some_in
    apply some_in
    exact both (pairLocal 1 (i+2) (i+2))
      (both (pairLocal 0 (i+2) (j+2)) (pairLocal (k+2) 1 0))
  apply switch a
  intro M s
  constructor
  · rintro ⟨_,_,_,_,rfl,rfl,e⟩
    exact e
  intro e
  rw [e]
  exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),_,
    (M.laws.pair_spec _ _ _).mpr (.inr rfl),rfl,rfl,rfl⟩

theorem graphLocal (k i j : Nat) : Local (fun M s => M.atPair (s k) (s i) (s j)) := by
  have a : Local (fun M s => ∃ t, M.mem t (s k) ∧ t = M.ordered (s i) (s j)) := by
    apply some_in
    exact orderLocal 0 (i+1) (j+1)
  exact switch a fun _ _ => ⟨by rintro ⟨_,h,rfl⟩;exact h,fun h => ⟨_,h,rfl⟩⟩


theorem lifted_local : Local (fun V s => Lifted V (s 1) (s 2) (s 3) (s 0)) := by
  have a : Local (fun V s => V.sub (s 0) (s 1) ∧ ∀ x, V.mem x (s 1) →
      (V.mem x (s 0) ↔ ∃ d, V.mem d (s 3) ∧ V.atPair (s 2) x d)) := by
    apply both
    · unfold Sets.sub
      apply each
      exact atom 0 2
    apply each
    apply iff_local (atom 0 1)
    apply some_in
    exact graphLocal 4 1 0
  apply switch a
  intro V s
  constructor
  · rintro ⟨u,v⟩ x
    exact ⟨fun k => ⟨u _ k,(v _ (u _ k)).mp k⟩,fun k => (v _ k.1).mpr k.2⟩
  exact fun h => ⟨fun _ v => ((h _).mp v).1,fun _ m => (h _).trans (and_iff_right m)⟩

end IU13B1.Gap
