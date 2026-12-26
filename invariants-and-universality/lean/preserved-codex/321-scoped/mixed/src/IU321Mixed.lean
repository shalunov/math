import IU321Tests

/-! The mixed-answer step in §3.2.1. All comparisons use the very same
embedding obtained from one application of the independent ordinal clause. -/

open Set Function

namespace IU321

universe u v w

variable {I : Type u} {Y : Type v} (n : I → ℕ) (f : ∀ i, (Fin (n i) ↪ X) → Y)

theorem probe_on_joint (e : Xh ↪ X) {i j : I} (p : Pattern (n i) (n j))
    {s : Fin (n i) ↪ Xh} {t : Fin (n j) ↪ Xh} {x : Fin p.k ↪ Xh}
    (hx : joint s t = x ∘ p.π) :
    probe.{u,v,w} n f ⟨i, j, p⟩ (x.trans e) =
      bit (f i (s.trans e) = f j (t.trans e)) := by
  have hl : (leftMap p).trans (x.trans e) = s.trans e :=
    Embedding.ext fun a => congrArg e (congrFun hx (Sum.inl a)).symm
  have hr : (rightMap p).trans (x.trans e) = t.trans e :=
    Embedding.ext fun b => congrArg e (congrFun hx (Sum.inr b)).symm
  change bit (f i ((leftMap p).trans (x.trans e)) = f j ((rightMap p).trans (x.trans e))) = _
  rw [hl, hr]

/-- No loss of the copy witness in passing from the ordinal roster to
the mixed equivalences. In particular this applies to an embedding
that simultaneously satisfies further conclusions of §3.1.1. -/
theorem mixed_on_same_copy (e : Xh ↪ X)
    (h : ∀ (r : Roster n) (x y : Fin r.2.2.k ↪ Xh), shape x = shape y →
      probe.{u,v,w} n f r (x.trans e) = probe n f r (y.trans e)) : MixedOn n f e := by
  intro i j s s' t t' he
  obtain ⟨p, x, y, hx, hy, hs⟩ := joint_compression he
  have hxy := h ⟨i, j, p⟩ x y hs
  apply (bit_eq.{w} _ _).mp
  exact (probe_on_joint n f e p hx).symm.trans (hxy.trans (probe_on_joint n f e p hy))

/-- ZFC reduction of the mixed equality theorem to the ordinal part of
§3.1.1. The only regularity assumed of the original family is the Borel
truth set for each pair of tags on their jointly padded valid arrays. -/
theorem common_mixed_from_ordinals [Countable I]
    (ord : OrdinalCopy.{u,w}) (hf : MixedBorel n f) :
    ∃ e : Xh ↪ X, BorelLift e ∧ PreservesShapes e ∧ MixedOn n f e := by
  obtain ⟨e, hL, hS, h⟩ := ord (fun r : Roster n => r.2.2.k)
    (probe n f) (probe_borel n f hf)
  exact ⟨e, hL, hS, mixed_on_same_copy n f e h⟩

end IU321
