import Manthe.History
import LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.BorelDeterminacy

open Set Function MeasureTheory
open InvariantsUniversality.JPCube (Cantor)
open Descriptive Tree GaleStewartGame
open scoped Stream'.Discrete

namespace InvariantsUniversality.SmoothFiber9416

theorem actualBorelBinaryDeterminacy_from_pinned_Manthe : BorelBinaryDeterminacy := by
  intro W hW
  let G := actualMantheNativeGame W
  have hDet : G.IsDetermined := GaleStewartGame.borel_determinacy
    (actualMantheNativeGame_borelPayoff W hW) actualMantheFullBoolTree_pruned
  obtain ⟨p,S,hS⟩ := hDet
  obtain ⟨s,hs⟩ := every_history_strategy_has_tape (actualMantheStrategyTable S)
  have hPlay (c : Cantor) : actualMantheReplyPlay p s c ∈
      Subtype.val '' (p.payoff G) := hS (actualMantheReplyPlay_compatible S s c hs)
  cases p with
  | zero =>
      refine Or.inl ⟨s, ?_⟩
      intro c
      obtain ⟨play,hp,hEq⟩ := hPlay c
      change actualMantheEvenOdd play.val ∈ W at hp
      rw [hEq] at hp
      simpa only [actualMantheReplyPlay, actualMantheEvenOdd_play] using hp
  | one =>
      refine Or.inr ⟨s, ?_⟩
      intro c
      obtain ⟨play,hp,hEq⟩ := hPlay c
      change actualMantheEvenOdd play.val ∉ W at hp
      rw [hEq] at hp
      simpa only [actualMantheReplyPlay, actualMantheEvenOdd_play] using hp

end InvariantsUniversality.SmoothFiber9416

#print axioms GaleStewartGame.borel_determinacy
#print axioms InvariantsUniversality.SmoothFiber9416.actualBorelBinaryDeterminacy_from_pinned_Manthe
