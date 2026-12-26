import IU822Tree
import IU822Baire

/-!
Read the paired tape along a surviving branch in the prescribed-law game.
A compatible move at position 2k certifies the kth bit of the represented
real. Continuity of path prefixes therefore yields continuity of the
winning records, even when the supplied path relation is not a graph.
-/
namespace IU822Internal
open FirstOrder FirstOrder.Language Code DiagProb Oracle StrategyCoding CodeChoice
universe u
variable {M : Type u} [L.Structure M]

def followsPath (s G r z : M) : Prop :=
  baire z ∧ followsI z s ∧ ∀ i, nat i →
    ∃ p a, prefixOf z p i ∧ app z i a ∧ moveFits s G p a r

theorem Code.dfollowsPath {α : Type} (s G r z : α) :
    Expressible (M := M) (fun valuation => followsPath (valuation s) (valuation G) (valuation r) (valuation z)) :=
  (dand (dbaire z) (dand (dfollowsI z s) (dall (dimp (dnat (.inr ())) (dex (dex (dand (dprefixOf (.inl (.inl (.inl z))) (.inl (.inr ())) (.inl (.inl (.inr ())))) (dand (dapp (.inl (.inl (.inl z))) (.inl (.inl (.inr ()))) (.inr ())) (dmoveFits (.inl (.inl (.inl s))) (.inl (.inl (.inl G))) (.inl (.inr ())) (.inr ()) (.inl (.inl (.inl r))))))))))))


/-- A shared move at the doubled index fixes both output bits. -/
theorem writesPair.coordinates (h : M ⊨ zf) {z y r w t u k i : M}
    (hz : writesPair z r w) (hy : writesPair y t u) (hby : baire y)
    (hi : add k k i) (he : ∀ q, app z i q ↔ app y i q) :
    (∀ a, app r k a ↔ app t k a) ∧ (∀ b, app w k b ↔ app u k b) := by
  obtain ⟨e, q, a, b, hke, hq, hab, ha, hb⟩ := hz.2.2 k hi.nat.1
  obtain ⟨f, p, c, d, hkf, hp, hcd, hc, hd⟩ := hy.2.2 k hi.nat.1
  have ee := zf_add_unique h hke hi
  have ef := zf_add_unique h hkf hi
  subst e f
  obtain ⟨_, _, gy⟩ := hby
  have ep := app_unique gy hp ((he q).mp hq)
  subst p
  obtain ⟨rfl, rfl⟩ := hab.inj h hcd
  exact ⟨eq_move (hz.1.baire h) (hy.1.baire h) ha hc,
    eq_move (hz.2.1.baire h) (hy.2.1.baire h) hb hd⟩

theorem followsPath.written_real (h : M ⊨ zf) {s G r z x w : M} (hr : binary r)
    (hp : followsPath s G r z) (hw : writesPair z x w) : x = r := by
  refine SplitProof.binary_ext h hw.1 hr ?_
  intro k hk b
  obtain ⟨i, hi⟩ := zf_add h hk hk
  obtain ⟨p, a, hpz, ha, hfit⟩ := hp.2.2 i hi.nat.2.2
  obtain ⟨y, t, u, l, j, _, _, _, hy, _, htu, hpy, ha', hj, _, _, _, _, hag⟩ := hfit
  have el := length_unique h hpy.1 hpz.1
  subst l
  have he := eq_move hp.1 hy ha ha'
  have hreal := (hw.coordinates h htu hy hi he).1
  exact (hreal b).trans (hag k ((hj k).mpr (Maximal.sum_lower h hi)) b)

theorem followsPath.result (h : M ⊨ zf) {A μ β P s G r z : M}
    (hwin : ∀ z, baire z → followsI z s → solovay A μ β P z)
    (hr : binary r) (hp : followsPath s G r z) :
    mem r P ∧ ∃ w, writesPair z r w ∧ winningCode A r w := by
  obtain ⟨x, w, hw, hx, hc, _⟩ := hwin z hp.1 hp.2.1
  have ex := hp.written_real h hr hw
  subst x
  exact ⟨hx, w, hw, hc⟩

namespace Readout

def recordAt (T r w : M) : Prop := ∃ z, app T r z ∧ writesPair z r w

def recordEntry (T r q : M) : Prop := ∃ w, orderedPair q r w ∧ recordAt T r w

private theorem drecordAt {α : Type} (T r w : α) :
    Expressible (M := M) (fun valuation => recordAt (valuation T) (valuation r) (valuation w)) :=
  (dex (dand (dapp (.inl T) (.inl r) (.inr ())) (dwritesPair (.inr ()) (.inl r) (.inl w))))


private theorem drecordEntry {α : Type} (T r q : α) :
    Expressible (M := M) (fun valuation => recordEntry (valuation T) (valuation r) (valuation q)) :=
  (dex (dand (dorderedPair (.inl q) (.inl r) (.inr ())) (drecordAt (.inl T) (.inl r) (.inr ()))))



theorem stable (h : M ⊨ zf) {s G D T : M}
    (hp : ∀ r z, mem r D → app T r z → followsPath s G r z)
    (hc : ∀ r z i, mem r D → app T r z → nat i → ∃ n, nat n ∧
      ∀ x y, mem x D → app T x y → agrees x r n → agrees z y i)
    {r w k : M} (hr : mem r D) (hw : recordAt T r w) (hk : nat k) :
    ∃ n, nat n ∧ ∀ x u, mem x D → agrees x r n → recordAt T x u →
      ∀ b, app w k b ↔ app u k b := by
  obtain ⟨z, hz, hzw⟩ := hw
  obtain ⟨i, hi⟩ := zf_add h hk hk
  obtain ⟨j, hj⟩ := zf_succ h i
  obtain ⟨n, hn, hag⟩ := hc r z j hr hz (nat.succ h hi.nat.2.2 hj)
  refine ⟨n, hn, ?_⟩
  rintro x u hx ha ⟨y, hy, hyu⟩
  exact (hzw.coordinates h hyu (hp x y hx hy).1 hi (hag x y hx hy ha i hj.self)).2

end Readout

open Readout

/-- Replacement on the represented Cantor domain builds one internal
winning-record graph. The prefix assumption also gives functionality. -/
theorem zf_readout (h : M ⊨ zf) {A μ β P s G D T : M}
    (hwin : ∀ z, baire z → followsI z s → solovay A μ β P z)
    (hD : cantorSubset D)
    (ht : ∀ r, mem r D → ∃ z, app T r z)
    (hp : ∀ r z, mem r D → app T r z → followsPath s G r z)
    (hc : ∀ r z i, mem r D → app T r z → nat i → ∃ n, nat n ∧
      ∀ x y, mem x D → app T x y → agrees x r n → agrees z y i) :
    sub D P ∧ ∃ R C, graph R D C ∧
      (∀ r w, mem r D → app R r w → winningCode A r w) ∧ pieceContinuous D R := by
  constructor
  · intro r hr
    obtain ⟨z, hz⟩ := ht r hr
    exact ((hp r z hr hz).result h hwin (hD r hr)).1
  obtain ⟨C, hC⟩ := zf_binaryCarrier h
  have hd : (Set.univ : Set M).Definable₂ L {q | recordEntry T q.1 q.2} :=
    parameters (M := M) (n := 1) (k := 2)
      (drecordEntry (α := Fin 1 ⊕ Fin 2) (.inl 0) (.inr 0) (.inr 1)) ![T]
  have hf : ∀ r, mem r D → ∃! w, recordAt T r w := by
    intro r hr
    obtain ⟨z, hz⟩ := ht r hr
    obtain ⟨w, hw, _⟩ := ((hp r z hr hz).result h hwin (hD r hr)).2
    refine ⟨w, ⟨z, hz, hw⟩, ?_⟩
    rintro u ⟨y, hy, hu⟩
    refine SplitProof.binary_ext h hu.2.1 hw.2.1 ?_
    intro k hk
    obtain ⟨n, _, hn⟩ := stable h hp hc hr (show recordAt T r u from ⟨y, hy, hu⟩) hk
    exact hn r w hr (agrees_refl r n) ⟨z, hz, hw⟩
  have hcod : ∀ r w, mem r D → recordAt T r w → mem w C := by
    rintro r w _ ⟨_, _, hw⟩
    exact (hC w).mpr hw.2.1
  obtain ⟨R, hg, he⟩ := replaceGraph h D C (recordAt T) hd hf hcod
  refine ⟨R, C, hg, ?_, ?_⟩
  · intro r w hr hw
    obtain ⟨z, hz, hzw⟩ := (he r w hr).mp hw
    obtain ⟨u, hzu, hu⟩ := ((hp r z hr hz).result h hwin (hD r hr)).2
    have eu := (hzu.unique h (hp r z hr hz).1 hzw).2
    exact eu ▸ hu
  · intro r w hr hw k hk
    obtain ⟨n, hn, hag⟩ := stable h hp hc hr ((he r w hr).mp hw) hk
    exact ⟨n, hn, fun x u hx ha hu => hag x u hx ha ((he x u hx).mp hu)⟩

end IU822Internal
