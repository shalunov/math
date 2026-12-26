import IU822Budget
import IU822Tree
import IU822Prune

/-!
A closed positive domain for the prescribed-law game. The envelope of
the empty history covers all outcomes. Removing the open errors keeps a
point in each closed approximation whose envelope contains that point.
-/
namespace IU822Internal
open FirstOrder FirstOrder.Language DiagProb StrategyCoding MeasureLimits
universe u
variable {M : Type u} [L.Structure M]

namespace Survival

theorem error_open {J V : M} (ho : ∀ k E, nat k → app J k E → openCantor E)
    (hu : unionOf J V) : openCantor V := by
  constructor
  · intro r hr
    obtain ⟨k, E, hk, he, hm⟩ := (hu r).mp hr
    exact (ho k E hk he).1 r hm
  · intro r hr
    obtain ⟨k, E, hk, he, hm⟩ := (hu r).mp hr
    obtain ⟨n, hn, ha⟩ := (ho k E hk he).2 r hm
    exact ⟨n, hn, fun x hx hag => (hu x).mpr ⟨k, E, hk, he, ha x hx hag⟩⟩

theorem outside_error {J V k U E W r : M} (hu : unionOf J V)
    (hk : nat k) (he : app J k E) (hd : ∀ x, mem x E ↔ mem x U ∧ ¬mem x W)
    (hr : mem r U) (hout : ¬mem r V) : mem r W := by
  by_contra hmiss
  exact hout ((hu r).mpr ⟨k, E, hk, he, (hd r).mpr ⟨hr, hmiss⟩⟩)

theorem closed_remainder {J V k U E W D : M} (hu : unionOf J V)
    (ho : openCantor V) (hk : nat k) (he : app J k E) (hw : closedCantor W)
    (hsub : sub W U) (hd : ∀ x, mem x E ↔ mem x U ∧ ¬mem x W)
    (hD : ∀ r, mem r D ↔ mem r U ∧ ¬mem r V) : closedCantor D := by
  have hDW : sub D W := fun r hr =>
    outside_error hu hk he hd ((hD r).mp hr).1 ((hD r).mp hr).2
  refine ⟨fun r hr => hw.1 r (hDW r hr), ?_⟩
  intro r hr hm
  by_cases hv : mem r V
  · obtain ⟨n, hn, ha⟩ := ho.2 r hv
    exact ⟨n, hn, fun x hx hag hmem => ((hD x).mp hmem).2 (ha x hx hag)⟩
  · have hnw : ¬mem r W := fun h => hm ((hD r).mpr ⟨hsub r h, hv⟩)
    obtain ⟨n, hn, ha⟩ := hw.2 r hr hnw
    exact ⟨n, hn, fun x hx hag hmem => ha x hx hag (hDW x hmem)⟩

theorem empty_history (h : M ⊨ zf) {e : M} (he : zero e) : history e e := by
  obtain ⟨w, hw⟩ := zf_omega h
  exact ⟨w, hw, hw.1.mem_zero h he, fun p hp => (he p hp).elim,
    fun i hi => (he i hi).elim⟩

theorem root_live (h : M ⊨ zf) {G e k U r : M} (he : zero e)
    (hk : enc e k) (hu : app G k U) (hr : mem r U) :
    ∀ p i, history p i → zero i → liveAt G p r := by
  intro p i hp hi
  have hzp : zero p := by
    obtain ⟨_, _, _, gp⟩ := hp
    intro q hq
    obtain ⟨j, _, hj, _⟩ := gp.1 q hq
    exact hi j hj
  have eq := zf_zero_unique h hzp he
  subst p
  exact ⟨k, U, hk, hu, hr⟩

end Survival

theorem ad_surviving (h : M ⊨ zf) (had : internalAD M) {s μ b : M}
    (hm : borelProbability μ) (hb : unitCut b) (hp : ¬zero b)
    (hbig : ∀ U v, openCantor U → app μ U v →
      (∀ z r w, baire z → followsI z s → writesPair z r w → mem r U) → ¬sub v b) :
    ∃ G D x, enveloped s G ∧ closedCantor D ∧ app μ D x ∧ ¬zero x ∧
      ∀ r, mem r D → survives s G r := by
  obtain ⟨F, C, hf, hinput⟩ := zf_represented h s
  have hX : ∀ k X, nat k → app F k X → cantorSubset X :=
    fun k X hk hx r hr => ((hinput k X hk hx r).mp hr).binary
  obtain ⟨B, Y, hB, hcut, hbudget⟩ := zf_budget_cut h hm hb hp
  obtain ⟨G, Z, hg, hlow⟩ := ad_openEnvelopes h had hm hf hX hB hcut
  have henv : enveloped s G := by
    intro k U hk hu
    obtain ⟨X, hx⟩ := read hf hk
    obtain ⟨a, ha⟩ := read hB hk
    have hc := (hlow k X a U hk hx ha hu).1
    exact ⟨hc.1, fun r hr => hc.2.2 r ((hinput k X hk hx r).mpr hr)⟩
  obtain ⟨J, T, hj, hcharge, hopen, hprune⟩ := zf_prune h hm hf hg hB hinput hcut hlow
  obtain ⟨V, v, _, hunion, hV, hsmall⟩ := hbudget J T hj hcharge
  have ho := Survival.error_open hopen hunion
  obtain ⟨e, he⟩ := zf_empty h
  have hh := Survival.empty_history h he
  obtain ⟨k, hk, _⟩ := enc_total h hh
  obtain ⟨U, hu⟩ := read hg hk.nat
  obtain ⟨huOpen, hcover⟩ := henv k U hk.nat hu
  obtain ⟨u, hU, _⟩ := hm.value (huOpen.borel h)
  have hlarge : ¬sub u b := by
    apply hbig U u huOpen hU
    intro z r w hz hs hw
    exact hcover r ⟨z, w, e, e, hz, hs, hw, ⟨hh, fun i hi => (he i hi).elim⟩, hk⟩
  obtain ⟨D, x, _, hD, hx, hpos⟩ := zf_budget_remainder h hm hU hV hlarge hsmall
  obtain ⟨E, hE⟩ := read hj hk.nat
  obtain ⟨W, hw, hsub, hd, _⟩ := hprune k E U hk.nat hE hu
  have hclosed := Survival.closed_remainder hunion ho hk.nat hE hw hsub hd hD
  refine ⟨G, D, x, henv, hclosed, hx, hpos, ?_⟩
  intro r hr
  obtain ⟨hrU, hrV⟩ := (hD r).mp hr
  refine ⟨hclosed.1 r hr, Survival.root_live h he hk hu hrU, ?_⟩
  rintro p ⟨l, L, hpl, hL, hrL⟩
  obtain ⟨E', hE'⟩ := read hj hpl.nat
  obtain ⟨W', _, _, hd', hfit⟩ := hprune l E' L hpl.nat hE' hL
  have hrW' := Survival.outside_error hunion hpl.nat hE' hd' hrL hrV
  obtain ⟨q, a, hql, hm'⟩ := hfit r hrW'
  exact ⟨a, hql.inj h hpl ▸ hm'⟩

end IU822Internal
