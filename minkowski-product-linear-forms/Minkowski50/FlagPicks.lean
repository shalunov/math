module

public import Minkowski50.FlagSelect

@[expose] public section

open Real Filter Topology Finset Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Flags
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*}

open scoped Classical
set_option linter.unusedSectionVars false
variable {d k : ℕ}

structure Picks (A : Blocker ι E d) (k : ℕ) where
  b : Finset ι → E
  P : Finset E
  C : ℝ
  c0 : 0 ≤ C
  bounds : ∀ (s : Finset ι), s.Nonempty → s.card ≤ k → ∀ x, active A s x →
    b s ∈ P ∧ -C ≤ ⟪x,b s⟫
  good : ∀ (V : Finset (Finset ι)), Set.InjOn Finset.card (V : Set (Finset ι)) →
    ∀ x, (∀ s ∈ V, s.Nonempty ∧ s.card ≤ k ∧ active A s x) → Positive (V.image b)

lemma picks (A : Blocker ι E d) (k : ℕ) : Nonempty (Picks A k) := by
  induction k with
  | zero =>
    refine ⟨⟨fun _ => 0,∅,0,le_rfl,fun s hs hk => (not_lt.mpr hk (Finset.card_pos.mpr hs)).elim,
      fun V _ x h => ⟨0,fun p hp => ?_⟩⟩⟩
    obtain ⟨s,hs,_⟩ := Finset.mem_image.mp hp
    exact (not_lt.mpr (h s hs).2.1 (Finset.card_pos.mpr (h s hs).1)).elim
  | succ k ih =>
    obtain ⟨G⟩ := ih
    obtain ⟨q,P,C,hP,hC,hq⟩ := next_level A G.P G.C G.c0 k
    let b := fun s : Finset ι => if s.card = k+1 then q s else G.b s
    have hold (s : Finset ι) (hs : s.card ≤ k) : b s = G.b s := if_neg (by omega)
    have hnew (s : Finset ι) (hs : s.card = k+1) : b s = q s := if_pos hs
    refine ⟨⟨b,P,C,G.c0.trans hC,?_,?_⟩⟩
    · intro s hs hk x hx
      by_cases he : s.card = k+1
      · rw [hnew _ he]
        exact ⟨(hq s he x hx).1,(hq s he x hx).2.1⟩
      · have hk' : s.card ≤ k := by omega
        rw [hold s hk']
        obtain ⟨hm,hl⟩ := G.bounds s hs hk' x hx
        exact ⟨hP hm,(neg_le_neg hC).trans hl⟩
    · intro V hin x ha
      by_cases hh : ∃ s ∈ V, s.card = k+1
      · obtain ⟨s,hs,he⟩ := hh
        let W := V.erase s
        have hi : Set.InjOn Finset.card (W : Set (Finset ι)) :=
          hin.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
        have hw : ∀ u ∈ W, u.Nonempty ∧ u.card ≤ k ∧ active A u x := by
          intro u hu
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hu
          obtain ⟨hn,hk,hu'⟩ := ha u hm
          have hf : u.card ≠ k+1 := fun h => hne (hin hm hs (h.trans he.symm))
          exact ⟨hn,by omega,hu'⟩
        have hb : W.image b = W.image G.b := Finset.image_congr (fun u hu => hold u (hw u hu).2.1)
        have him : V.image b = insert (q s) (W.image G.b) := by
          rw [← hb, ← hnew s he, ← Finset.image_insert]
          exact congrArg (Finset.image b) (Finset.insert_erase hs).symm
        rw [him]
        have hbd : ∀ u ∈ W, G.b u ∈ G.P ∧ -G.C ≤ ⟪x,G.b u⟫ := by
          intro u hu
          obtain ⟨hn,hk,hu'⟩ := hw u hu
          exact G.bounds u hn hk x hu'
        refine (hq s he x (ha s hs).2.2).2.2 _
          (Finset.image_subset_iff.mpr (fun u hu => (hbd u hu).1))
          (Finset.card_image_le.trans ?_) (G.good W hi x hw) ?_
        · have hle : W.card ≤ (Finset.Icc 1 k).card := by
            apply Finset.card_le_card_of_injOn Finset.card _ hi
            intro u hu
            exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (hw u hu).1,(hw u hu).2.1⟩
          simpa [Nat.card_Icc] using hle
        · intro p hp
          obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
          exact (hbd u hu).2
      · have hw : ∀ s ∈ V, s.Nonempty ∧ s.card ≤ k ∧ active A s x := by
          intro s hs
          obtain ⟨hn,hk,hx⟩ := ha s hs
          have hf : s.card ≠ k+1 := fun h => hh ⟨s,hs,h⟩
          exact ⟨hn,by omega,hx⟩
        have hb : V.image b = V.image G.b := Finset.image_congr (fun u hu => hold u (hw u hu).2.1)
        rw [hb]
        exact G.good V hin x hw

end Inhomogeneous.Flags
end
