import IU632Model

namespace InvariantsUniversality.Chapter6.InternalJ
open IU823FO IU16410
universe u
variable {M : Model.{u}}

/-- On a graph, the unique ordered-pair read agrees with membership application. -/
theorem read_spec {A B : M.obj → Prop} {g x y : M.obj}
    (hg : graph M.mem g A B) (h : app M.mem g x y) : read M g x = y := by
  have typed (z) (hz : M.atPair g x z) : A x ∧ B z := by
    obtain ⟨a, b, ha, hb, hp⟩ := hg.1 _ hz
    obtain ⟨rfl, rfl⟩ := op_inj (M := M) ((op_iff M a b _).mp hp)
    exact ⟨ha, hb⟩
  have hy := (app_iff M g x y).mp h
  obtain ⟨hx, hby⟩ := typed y hy
  apply pick_spec (p := M.atPair g x) hy
  intro z hz
  exact (hg.2 x hx).unique ⟨(typed z hz).2, (app_iff M g x z).mpr hz⟩ ⟨hby, h⟩

theorem tripleSet (Q : M.obj) : ∃ T, ∀ t, M.mem t T ↔ triple M.mem Q t := by
  obtain ⟨T, hT⟩ := sep (M := M) (M.power Q) (p := triple M.mem Q)
    (by unfold triple sub; fo)
  refine ⟨T, fun t => (hT t).trans ?_⟩
  exact ⟨And.right, fun h => ⟨(M.power_spec _ _).mpr h.1, h⟩⟩

/-- Build the composite graph once on the internal set of unordered triples. -/
theorem post_hits {Q S : M.obj} {B : M.obj → Prop}
    (h : hits M.mem Q (fun a => M.mem a S)) (f : Onto (M := M) S B) :
    hits M.mem Q B := by
  obtain ⟨j, hj, hit⟩ := h
  obtain ⟨g, hg, onto⟩ := f
  obtain ⟨T, hT⟩ := tripleSet (M := M) Q
  have d : V (base M) (fun t => read M g (read M j t)) :=
    (V.const g).rd ((V.const j).rd (V.root M))
  obtain ⟨k, hk, he⟩ := graph_exists_on (M := M) T (B := B) d (by
    intro t ht
    obtain ⟨a, ⟨ha, hja⟩, _⟩ := hj.2 t ((hT t).mp ht)
    obtain ⟨b, ⟨hb, hgb⟩, _⟩ := hg.2 a ha
    rw [read_spec hj hja, read_spec hg hgb]
    exact hb)
  have eq : (fun t => M.mem t T) = triple M.mem Q := funext fun t => propext (hT t)
  rw [eq] at hk
  refine ⟨k, hk, ?_⟩
  intro s hs b hb
  obtain ⟨a, ha, hgb⟩ := onto b hb
  obtain ⟨t, ht, hja⟩ := hit s hs a ha
  have htQ : triple M.mem Q t := ⟨fun x hx => hs.1 x (ht.1 x hx), ht.2⟩
  have hap := he t ((hT t).mpr htQ)
  rw [read_spec hj hja, read_spec hg hgb] at hap
  exact ⟨t, ht, hap⟩

end InvariantsUniversality.Chapter6.InternalJ
