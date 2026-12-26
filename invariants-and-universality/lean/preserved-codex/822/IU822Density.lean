import IU822Boundary
import IU822Continue
import IU822Baire

/-!
Density for the two-move requirements in the category game. Given a legal
history matching the requested real, an opponent may extend its last block
past any prescribed length. The winning strategy's reply is still legal.
An extension of that reply gives a point in the requested neighborhood.
-/
namespace IU822Internal
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb JoinProof
universe u
variable {M : Type u} [L.Structure M]

namespace ReplyDensity

theorem next_turn (h : M ⊨ zf) {b i j : M} (hi : nat i)
    (own : ¬owns b i) (hij : succ i j) : owns b j := by
  obtain ⟨k, ⟨e, he, hei | hei⟩, _⟩ := position_unique h hi
  · subst e
    have hb : ¬zero b := fun hz => own ⟨k, i, he, .inl ⟨hz, rfl⟩⟩
    exact ⟨k, i, he, .inr ⟨hb, hij⟩⟩
  · have hb : zero b := Classical.byContradiction fun hn => own ⟨k, e, he, .inr ⟨hn, hei⟩⟩
    obtain ⟨l, hl⟩ := zf_succ h k
    exact ⟨l, j, dbl_step h he hl hei hij, .inl ⟨hb, rfl⟩⟩

theorem push_obeys (h : M ⊨ zf) {s b p q i j : M} (hi : nat i)
    (ho : obeys s b p i) (own : ¬owns b i) (hij : succ i j)
    (hpq : prefixOf q p i) : obeys s b q j := by
  intro k hk hkown
  rcases (hij k).mp hk with hki | hki
  · obtain ⟨t, a, ht, hs, ha⟩ := ho k hki hkown
    refine ⟨t, a, ⟨ht.1, ?_⟩, hs, (hpq.2 k hki a).mp ha⟩
    exact fun l hl d => (ht.2 l hl d).trans (hpq.2 l (hi.transitive h k l hki hl) d)
  · subst k
    exact (own hkown).elim

theorem cutoff (h : M ⊨ zf) {p i n : M} (hi : nat i) (hn : nat n)
    (hl : priorLegal p i) :
    ∃ l, nat l ∧ mem i l ∧ mem n l ∧
      ∀ j, nat j → succ j i → ∃ t m c, blockAt p j t m c ∧ mem m l := by
  obtain ⟨d, hd, hid, hnd⟩ := DenseChoice.above h hi hn
  rcases zf_pred h hi with hz | ⟨j, _, hji⟩
  · exact ⟨d, hd, hid, hnd, fun j _ hji => (hz j hji.self).elim⟩
  · obtain ⟨t, m, c, ht, _⟩ := hl j hji.self
    obtain ⟨l, hnl, hdl, hml⟩ := DenseChoice.above h hd ht.1.length
    refine ⟨l, hnl, hnl.transitive h d i hdl hid, hnl.transitive h d n hdl hnd, ?_⟩
    intro k _ hki
    have e := succ_injective h hki hji
    subst k
    exact ⟨t, m, c, ht, hml⟩

theorem long_prefix (h : M ⊨ zf) {p i n r : M} (hi : nat i) (hn : nat n)
    (hl : priorLegal p i) (hr : binary r)
    (hprev : ∀ j q m d, mem j i → blockAt p j q m d → prefixOf r q m) :
    ∃ u l, shortBits u l ∧ mem i l ∧ mem n l ∧ prefixOf r u l ∧
      ∀ j, nat j → succ j i → ∃ t m c, blockAt p j t m c ∧ longer t m u l := by
  obtain ⟨l, hnl, hil, hnl', hcut⟩ := cutoff h hi hn hl
  obtain ⟨u, hu, _⟩ := zf_playPrefix h (hr.baire h) hnl
  have hshort : shortBits u l := by
    obtain ⟨_, _, _, ht, gr⟩ := hr
    obtain ⟨_, _, _, gu⟩ := hu.1
    exact ⟨hu.1, fun k a ha =>
      (ht a).mp (app_typed gr ((hu.2 k (app_typed gu ha).1 a).mp ha)).2⟩
  refine ⟨u, l, hshort, hil, hnl', hu, fun j hj hji => ?_⟩
  obtain ⟨t, m, c, ht, hml⟩ := hcut j hj hji
  have htr := hprev j t m c hji.self ht
  exact ⟨t, m, c, ht, hml, fun k hk a => (htr.2 k hk a).trans
    (hu.2 k (hnl.transitive h m k hml hk) a).symm⟩

theorem push (h : M ⊨ zf) {s b p i v u l : M} (hp : history p i)
    (ho : obeys s b p i) (hl : priorLegal p i) (own : ¬owns b i) (hv : bit v)
    (hu : shortBits u l) (hil : mem i l)
    (hext : ∀ j, nat j → succ j i → ∃ t m c, blockAt p j t m c ∧ longer t m u l) :
    ∃ j q a, succ i j ∧ history q j ∧ prefixOf q p i ∧ app q i a ∧
      blockAt q i u l v ∧ priorLegal q j ∧ obeys s b q j ∧ owns b j := by
  obtain ⟨w, hw, hiw, gp⟩ := hp
  have hi := (hw.mem_iff i).mp hiw
  obtain ⟨k, hk, _⟩ := enc_total h hu.1
  obtain ⟨a, ha⟩ := pairCode_total h hk.nat ((hw.mem_iff v).mp (bit_mem_omega h hw hv))
  obtain ⟨j, hij⟩ := zf_succ h i
  obtain ⟨q, gq, hqa, keep⟩ := gp.extend h hij ((hw.mem_iff a).mpr ha.2.2.1)
  have hpq : prefixOf q p i :=
    ⟨⟨w, hw, hiw, gp⟩, fun _ hit x => graph.mono_agreement gp gq keep hit x⟩
  have hblock : blockAt q i u l v := ⟨hu, hil, hv, k, a, hk, ha, hqa⟩
  refine ⟨j, q, a, hij, ⟨w, hw, hw.1.mem_succ h hiw hij, gq⟩, hpq, hqa, hblock,
    ?_, push_obeys h hi ho own hij hpq, next_turn h hi own hij⟩
  intro d hd
  rcases (hij d).mp hd with hdi | hdi
  · exact hl.transfer h hi hpq.2 d hdi
  · subst d
    refine ⟨u, l, v, hblock, fun t ht hti => ?_⟩
    obtain ⟨a', m, c, hb, hlong⟩ := hext t ht hti
    exact ⟨a', m, c, hb.transfer (keep t), hlong⟩

end ReplyDensity

theorem categoryWins.admits (h : M ⊨ zf) {A s b p i v r : M}
    (hw : categoryWins A s b) (hs : strategy s) (hp : history p i)
    (ho : obeys s b p i) (hl : priorLegal p i) (own : ¬owns b i) (hv : bit v)
    (hr : regularInput s r)
    (hprev : ∀ j q n d, mem j i → blockAt p j q n d → prefixOf r q n) :
    admitsReply s p v r := by
  obtain ⟨w, hW⟩ := zf_omega h
  have hnv := (hW.mem_iff v).mp (bit_mem_omega h hW hv)
  have hi : nat i := by
    obtain ⟨W, hw', hiw, _⟩ := hp
    exact ⟨W, hw', hiw⟩
  refine hr.success h hp hnv (fun n hn => ?_)
  obtain ⟨u, l, hu, hil, hnl, hru, hext⟩ := ReplyDensity.long_prefix h hi hn hl hr.1 hprev
  obtain ⟨j, q, a, hij, hq, hpq, hqa, hblock, hlq, hoq, hown⟩ :=
    ReplyDensity.push h hp ho hl own hv hu hil hext
  obtain ⟨z, hz, hqz, fi, fii⟩ := zf_continue h hs hq hoq
  have hj := hi.succ h hij
  have hprior : priorLegal z j := hlq.transfer h hj hqz.2
  have hleg := hw.legal_on_play h hz fi fii hown hprior
  obtain ⟨q', d, hq', hd, hzd⟩ := Continue.on_turn h fi fii hown
  have eq := CodeChoice.prefix_eq h (agrees_refl z j) hq' hqz
  subst q'
  have hpz : prefixOf z p i := ⟨hp, fun k hk x => (hpq.2 k hk x).trans
    (hqz.2 k ((hij k).mpr (.inl hk)) x)⟩
  have hza := (hqz.2 i hij.self a).mp hqa
  have hzu := hblock.transfer (z := z) (fun x => (hqz.2 i hij.self x).mp)
  have hkeep := hleg
  obtain ⟨t, m, c, ht, hprev'⟩ := hkeep
  obtain ⟨u', l', v', hu', hlong⟩ := hprev' i hi hij
  obtain ⟨eu, el, ev⟩ := blockAt.unique h hz hu' hzu
  subst u' l' v'
  obtain ⟨x, hx, hxt⟩ := ht.1.extend h
  refine ⟨x, hx, ?_, a, m, z, i, j, q, d, u, l, t, c, hz, hpz, hij, hza,
    hprior i hij.self, hzu, hqz, hd, hzd, hleg, ht, hxt⟩
  intro k hk y
  have hkl := hu.length.transitive h n k hnl hk
  have hkm := ht.1.length.transitive h l k hlong.1 hkl
  exact (hxt.2 k hkm y).symm.trans ((hlong.2 k hkl y).symm.trans (hru.2 k hkl y))

end IU822Internal
