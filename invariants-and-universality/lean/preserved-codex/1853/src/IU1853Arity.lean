import IU1853CarrierHDHL
import Mathlib.Data.Fintype.Option

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

/-- Reindex both the vector roots and the matrix factors along the
same equivalence, preserving their actual levels. -/
theorem oneHD_equiv {ι κ : Type} (e : ι ≃ κ) (h : OneHD ι) : OneHD κ := by
  intro s hs h0 Q hno
  let P := {x : ι → BinNode | x ∘ e.symm ∈ Q}
  have read (z : κ → BinNode) : (z ∘ e) ∘ e.symm = z := by
    funext i
    exact congrArg z (e.apply_symm_apply i)
  have restrict (M : ι → Set BinNode) {z : κ → BinNode} (hz : InProduct (M ∘ e.symm) z) :
      InProduct M (z ∘ e) := by
    intro i
    have hx : z (e i) ∈ M (e.symm (e i)) := hz (e i)
    rwa [e.symm_apply_apply] at hx
  have hn : ¬ SomewhereBox s Pᶜ := by
    rintro ⟨d,r,hr,M,ht,hc,hbox⟩
    apply hno
    refine ⟨d,r ∘ e.symm,fun j => hr (e.symm j),M ∘ e.symm,fun j => ht (e.symm j),
      fun j => hc (e.symm j),?_⟩
    intro z hz hq
    apply hbox _ (restrict M hz)
    change (z ∘ e) ∘ e.symm ∈ Q
    rwa [read]
  obtain ⟨M,ht,hc,hbox⟩ := h s hs h0 P hn
  refine ⟨M ∘ e.symm,fun j => ht (e.symm j),fun j => hc (e.symm j),?_⟩
  intro z hz
  have hx : (z ∘ e) ∘ e.symm ∈ Q := hbox _ (restrict M hz)
  rwa [read] at hx

/-- In one coordinate any missed first-level cone gives a complementary
box on the second level. -/
theorem oneHD_unique (ι : Type) [Unique ι] : OneHD ι := by
  intro s _ _ Q hno
  let X := {x : BinNode | InTree s x ∧ (fun _ : ι => x) ∈ Q}
  have single (z : ι → BinNode) : (fun _ : ι => z default) = z :=
    funext fun i => congrArg z (Subsingleton.elim _ i)
  refine ⟨fun _ => X,fun _ _ hx => hx.1,?_,?_⟩
  · intro _ u hu
    by_contra hmiss
    apply hno
    let Y := {x : BinNode | x.length = s 2 ∧ u <+: x}
    refine ⟨2,fun _ => u,fun _ => ⟨1,Nat.lt_succ_self _,hu⟩,fun _ => Y,
      fun _ _ hx => ⟨2,hx.1⟩,fun _ x hx hp => ⟨x,⟨hx,hp⟩,List.prefix_rfl⟩,?_⟩
    intro z hz hq
    have hx : z default ∈ Y := hz default
    exact hmiss ⟨z default,⟨⟨2,hx.1⟩,(single z).symm ▸ hq⟩,hx.2⟩
  · intro z hz
    have hx : z default ∈ X := hz default
    exact single z ▸ hx.2

/-- Finite nonempty arity induction. The first option step gives the
one-coordinate case, and later steps use the given successor proof. -/
theorem oneHD_induction
    (step : ∀ (ι : Type) [Finite ι] [Nonempty ι], OneHD ι → OneHD (Option ι))
    (ι : Type) [Finite ι] [Nonempty ι] : OneHD ι := by
  refine Finite.induction_empty_option (P := fun α => Nonempty α → OneHD α)
    ?_ ?_ ?_ ι ‹Nonempty ι›
  · intro α β e ih hβ
    exact oneHD_equiv e (ih (hβ.map e.symm))
  · rintro ⟨x⟩
    exact PEmpty.elim x
  · intro α _ ih _
    cases isEmpty_or_nonempty α with
    | inl h => exact oneHD_unique (Option α)
    | inr h => exact step α (ih h)

/-- The last coordinate is indexed by none. -/
def glue {ι : Type} (z : ι → BinNode) (y : BinNode) : Option ι → BinNode
  | none => y
  | some i => z i

theorem glue_read {ι : Type} (z : Option ι → BinNode) :
    glue (fun i => z (some i)) (z none) = z := by
  funext i
  cases i <;> rfl

theorem no_avoid_glue {ι : Type} {s : ℕ → ℕ} {Q : Set (Option ι → BinNode)}
    (h : ¬ SomewhereBox s Qᶜ) : NoAvoidProduct s s (fun z y => glue z y ∈ Q) := by
  intro d r t hr ht M Y hm hy hc hY
  by_contra hmiss
  apply h
  let B (i : Option ι) := i.elim Y M
  refine ⟨d,glue r t,?_,B,?_,?_,?_⟩
  · rintro (_ | i)
    · exact ht
    · exact hr i
  · rintro (_ | i)
    · exact hy
    · exact hm i
  · rintro (_ | i)
    · exact hY
    · exact hc i
  · intro z hz hq
    exact hmiss ⟨fun i => z (some i),z none,fun i => hz (some i),hz none,
      (glue_read z).symm ▸ hq⟩

theorem dense_glue {ι : Type} {s : ℕ → ℕ} {Q : Set (Option ι → BinNode)}
    (h : ∃ (M : ι → Set BinNode) (Y : Set BinNode), OnTree s M ∧ Covers s 1 M ∧
      (∀ y ∈ Y, InTree s y) ∧ (∀ u : BinNode, u.length = s 1 → ∃ y ∈ Y, u <+: y) ∧
      ∀ y ∈ Y, ∀ z, InProduct M z → glue z y ∈ Q) : DenseBox s 1 Q := by
  obtain ⟨M,Y,hm,hc,hy,hY,hq⟩ := h
  refine ⟨fun i => i.elim Y M,?_,?_,?_⟩
  · rintro (_ | i)
    · exact hy
    · exact hm i
  · rintro (_ | i)
    · exact hY
    · exact hc i
  · intro z hz
    have he := hq (z none) (hz none) (fun i => z (some i)) (fun i => hz (some i))
    rwa [glue_read] at he

#print axioms oneHD_equiv
#print axioms oneHD_unique
#print axioms oneHD_induction
#print axioms glue_read
#print axioms no_avoid_glue
#print axioms dense_glue

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
