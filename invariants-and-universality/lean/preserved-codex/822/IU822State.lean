import IU822Records
import IU822Prec

/-! Internal prefix states of a natural play. At the next move, the fold in
the history code accumulates one more pair and its length increases by one.
The trace used for primitive recursion is built on the internal ordinal n+1. -/
namespace IU822Internal
open FirstOrder FirstOrder.Language Code Oracle StrategyCoding CodeChoice
universe u
variable {M : Type u} [L.Structure M]

def prefixCode (z i k : M) : Prop :=
  ∃ p, prefixOf z p i ∧ enc p k

def evenPrefixCode (z i k : M) : Prop :=
  ∃ e, add i i e ∧ prefixCode z e k

theorem Code.dprefixCode {α : Type} (z i k : α) :
    Expressible (M := M) (fun v => prefixCode (v z) (v i) (v k)) :=
  dex (dand (dprefixOf (.inl z) (.inr ()) (.inl i)) (denc (.inr ()) (.inl k)))

theorem Code.devenPrefixCode {α : Type} (z i k : α) :
    Expressible (M := M) (fun v => evenPrefixCode (v z) (v i) (v k)) :=
  dex (dand (dadd (.inl i) (.inl i) (.inr ())) (dprefixCode (.inl z) (.inr ()) (.inl k)))

theorem zf_playPrefix (h : M ⊨ zf) {z i : M} (hz : baire z) (hi : nat i) :
    ∃! p, prefixOf z p i := by
  obtain ⟨w, hw, gz⟩ := hz
  have hd : (Set.univ : Set M).Definable₂ L
      {q | ∃ a, orderedPair q.2 q.1 a ∧ app z q.1 a} :=
    parameters (M := M) (n := 1) (k := 2)
      (dex (dand (dorderedPair (α := (Fin 1 ⊕ Fin 2) ⊕ Unit)
        (.inl (.inr 1)) (.inl (.inr 0)) (.inr ()))
        (dapp (α := (Fin 1 ⊕ Fin 2) ⊕ Unit) (.inl (.inl 0)) (.inl (.inr 0)) (.inr ())))) ![z]
  obtain ⟨p, gp, hp⟩ := replaceGraph h i w (app z) hd
    (fun j hj => gz.2 j ((hw.mem_iff j).mpr (hi.mem_nat h j hj)))
    (fun _ _ _ ha => (app_typed gz ha).2)
  have he : prefixOf z p i :=
    ⟨⟨w, hw, (hw.mem_iff i).mpr hi, gp⟩, fun j hj b => hp j b hj⟩
  exact ⟨p, he, fun _ hq => prefix_eq h (DiagProb.agrees_refl z i) hq he⟩

theorem prefixCode.nat {z i k : M} (hk : prefixCode z i k) : nat k := by
  obtain ⟨_, _, henc⟩ := hk
  exact henc.nat

theorem prefixCode.index {z i k : M} (hk : prefixCode z i k) : IU822Internal.nat i := by
  obtain ⟨_, ⟨⟨w, hw, hi, _⟩, _⟩, _⟩ := hk
  exact ⟨w, hw, hi⟩

theorem prefixCode_total (h : M ⊨ zf) {z i : M} (hz : baire z) (hi : nat i) :
    ∃! k, prefixCode z i k := by
  obtain ⟨p, hp, hu⟩ := zf_playPrefix h hz hi
  obtain ⟨k, hk, hk'⟩ := enc_total h hp.1
  refine ⟨k, ⟨p, hp, hk⟩, ?_⟩
  rintro l ⟨q, hq, hl⟩
  have eq := hu q hq
  subst q
  exact hk' l hl

theorem prefixCode.zero_eq (h : M ⊨ zf) {z i k : M} (hk : prefixCode z i k)
    (hi : zero i) : k = i := by
  obtain ⟨p, hp, n, u, hn, hu, hpair⟩ := hk
  have en := history_length h hn hp.1
  subst n
  have eu := hu.zero_value h hi
  subst u
  have hnat := hi.nat h
  have ha := zf_add_zero h hnat hi
  exact hpair.unique h ⟨hnat, hnat, hnat,
    .inr ⟨hi i, i, i, zf_mul_zero h hnat hi, ha, ha⟩⟩

theorem prefixCode_zero (h : M ⊨ zf) {z i : M} (hz : baire z) (hi : zero i) :
    prefixCode z i i := by
  obtain ⟨k, hk, _⟩ := prefixCode_total h hz (hi.nat h)
  exact hk.zero_eq h hi ▸ hk

theorem prefixCode_step (h : M ⊨ zf) {z i j k a : M} (hz : baire z) (hij : succ i j)
    (hk : prefixCode z i k) (ha : app z i a) :
    ∃ u v k', pairCode i u k ∧ pairCode u a v ∧ pairCode j v k' ∧ prefixCode z j k' := by
  obtain ⟨k', hk', _⟩ := prefixCode_total h hz (nat.succ h hk.index hij)
  obtain ⟨p, hp, n, u, hn, hu, hku⟩ := hk
  obtain ⟨q, hq, m, v, hm, hv, hkv⟩ := hk'
  have en := history_length h hn hp.1
  have em := history_length h hm hq.1
  subst n m
  obtain ⟨u', b, hu', hb, hpair⟩ := hv.step h hij
  have eb : b = a := by
    obtain ⟨_, _, gz⟩ := hz
    exact app_unique gz ((hq.2 i hij.self b).mp hb) ha
  subst b
  have hrun : run p i u' := by
    obtain ⟨w, o, d, f, hw, ho, gf, hf0, hfi, hsteps⟩ := hu'
    refine ⟨w, o, d, f, hw, ho, gf, hf0, hfi, ?_⟩
    intro l hl
    obtain ⟨r, s, t, y, hr, hs, ht, hy, ht'⟩ := hsteps l hl
    have hlt := (hq.2 l ((hij l).mpr (.inl hl)) t).mp ht
    exact ⟨r, s, t, y, hr, hs, (hp.2 l hl t).mpr hlt, hy, ht'⟩
  have eu := run_unique h hn u' u hrun hu
  subst u'
  exact ⟨u, v, k', hku, hpair, hkv, q, hq, j, v, hm, hv, hkv⟩

theorem evenPrefixCode_iff (h : M ⊨ zf) {z i e k : M} (he : add i i e) :
    evenPrefixCode z i k ↔ prefixCode z e k := by
  refine ⟨?_, fun hk => ⟨e, he, hk⟩⟩
  rintro ⟨e', he', hk⟩
  exact zf_add_unique h he' he ▸ hk

theorem zf_evenPrefixTrace (h : M ⊨ zf) {z : M} (hz : baire z) :
    ∀ n, nat n → ∃ w d f, omega w ∧ succ n d ∧ graph f d w ∧
      ∀ i e k, mem i d → add i i e → (app f i k ↔ prefixCode z e k) := by
  intro n hn
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨d, hd⟩ := zf_succ h n
  have hnd := nat.succ h hn hd
  have hdef : (Set.univ : Set M).Definable₂ L
      {p | ∃ k, orderedPair p.2 p.1 k ∧ evenPrefixCode z p.1 k} :=
    parameters (M := M) (n := 1) (k := 2)
      (dex (dand (dorderedPair (α := (Fin 1 ⊕ Fin 2) ⊕ Unit)
        (.inl (.inr 1)) (.inl (.inr 0)) (.inr ()))
        (devenPrefixCode (α := (Fin 1 ⊕ Fin 2) ⊕ Unit)
          (.inl (.inl 0)) (.inl (.inr 0)) (.inr ())))) ![z]
  have hf : ∀ i, mem i d → ∃! k, evenPrefixCode z i k := by
    intro i hi
    have hni := hnd.mem_nat h i hi
    obtain ⟨e, he⟩ := zf_add h hni hni
    exact (existsUnique_congr (fun k => evenPrefixCode_iff (z := z) (k := k) h he)).mpr
      (prefixCode_total h hz he.nat.2.2)
  obtain ⟨f, gf, hread⟩ := replaceGraph h d w (evenPrefixCode z) hdef hf (by
    rintro _ k _ ⟨_, _, hk⟩
    exact (hw.mem_iff k).mpr hk.nat)
  exact ⟨w, d, f, hw, hd, gf, fun i _ k hi he => (hread i k hi).trans (evenPrefixCode_iff h he)⟩

end IU822Internal
