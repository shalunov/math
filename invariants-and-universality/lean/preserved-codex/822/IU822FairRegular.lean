import IU822FairContent
import IU822FairSeries

/-! Regularity of internal Borel sets for the fair-coin extension.
An open approximation of a countable union has two sources of error:
the total error of the individual approximations and the part left after
approximating the open union from inside by a coded clopen. -/
namespace IU822Internal.Fair
open FirstOrder FirstOrder.Language Code DiagProb Budget
universe u
variable {M : Type u} [L.Structure M]

namespace Regularity

theorem clopen (h : M ⊨ zf) (hc : FiniteContent h) {X : M}
    (ho : openCantor X) (hcl : closedCantor X) : regular X := by
  obtain ⟨V, hv, hvo⟩ := complement_open h hcl
  obtain ⟨o, hz⟩ := zf_empty h
  have hempty : meet2 X V o := fun r =>
    ⟨fun hr => (hz r hr).elim, fun hh => (((hv r).mp hh.2).2 hh.1).elim⟩
  refine ⟨ho.1, fun a b hf _ => ⟨X, V, ⟨ho, hvo, fun _ hr => hr,
    fun r hr hn => (hv r).mpr ⟨hr, hn⟩⟩, o, hempty, ?_⟩⟩
  exact (hc.empty o hz).increase (ratOf h hf).nonneg

theorem complement {X Y : M} (hx : regular X) (hy : outside X Y) : regular Y := by
  refine ⟨fun r hr => ((hy r).mp hr).1, fun a b hf hp => ?_⟩
  obtain ⟨U, V, ⟨hu, hv, hxu, hxv⟩, T, ht, hcap⟩ := hx.2 a b hf hp
  have hyv : sub Y V := fun r hr => hxv r ((hy r).mp hr).1 ((hy r).mp hr).2
  refine ⟨V, U, ⟨hv, hu, hyv, ?_⟩, T, fun r => (ht r).trans and_comm, hcap⟩
  exact fun r hr hn => hxu r (Classical.byContradiction fun hnx => hn ((hy r).mpr ⟨hr, hnx⟩))

theorem union_approx (h : M ⊨ zf) (had : internalAD M) (hc : FiniteContent h)
    {F D A : M} (hf : sequenceIn F D) (hr : ∀ i X, nat i → app F i X → regular X)
    (ha : unionOf F A) {t : Q h} (ht : 0 < t) : ∃ U V, appr A t U V := by
  obtain ⟨e, he, hsmall⟩ := Q.small_twice ht
  obtain ⟨G, Z, E, hg, heo, hce, hgo, heq⟩ :=
    ad_open_error h had hc.union hc.empty hf hr he
  obtain ⟨U, hu, huo⟩ := union_open_exists h hg (fun i _ hi => hgo i hi _)
  have hau : sub A U := by
    intro r hra
    obtain ⟨i, X, hi, hx, hrx⟩ := (ha r).mp hra
    obtain ⟨W, hw⟩ := MeasureLimits.read hg hi
    exact (hu r).mpr ⟨i, W, hi, hw, (heq i X W hi hx hw).1 r hrx⟩
  have herr (r : M) (hru : mem r U) (hn : ¬mem r A) : mem r E := by
    obtain ⟨i, W, hi, hw, hrw⟩ := (hu r).mp hru
    obtain ⟨X, hx⟩ := MeasureLimits.read hf hi
    exact (heq i X W hi hx hw).2 r hrw (fun hrx => hn ((ha r).mpr ⟨i, X, hi, hx, hrx⟩))
  obtain ⟨C, _, L, hban, hcu, hlo, hcl, hl⟩ := hc.approx_open huo he
  obtain ⟨B, hb, hbo⟩ := complement_open h hban.2.1
  obtain ⟨V, hv⟩ := zf_binaryUnion h B E
  have hvo := open_union hbo heo hv
  have hsep : separates A U V := by
    refine ⟨huo, hvo, hau, fun r hbin hn => (hv r).mpr ?_⟩
    by_cases hrc : mem r C
    · exact .inr (herr r (hcu r hrc) hn)
    · exact .inl ((hb r).mpr ⟨hbin, hrc⟩)
  obtain ⟨T, _, hmeet⟩ := open_inter h huo hvo
  obtain ⟨R, hR⟩ := zf_binaryUnion h L E
  have htr : sub T R := by
    intro r hrt
    obtain ⟨hru, hrv⟩ := (hmeet r).mp hrt
    exact (hR r).mpr (((hv r).mp hrv).imp_left
      (fun hrb => (hl r).mpr ⟨hru, ((hb r).mp hrb).2⟩))
  have hbound := hc.union L E R hlo heo hR e e hcl hce
  exact ⟨U, V, hsep, T, hmeet, (hbound.restrict htr).increase hsmall.le⟩

theorem countable_union (h : M ⊨ zf) (had : internalAD M) (hc : FiniteContent h)
    {F D A : M} (hf : sequenceIn F D) (hr : ∀ i X, nat i → app F i X → regular X)
    (ha : unionOf F A) : regular A := by
  constructor
  · intro r hra
    obtain ⟨i, X, hi, hx, hrx⟩ := (ha r).mp hra
    exact (hr i X hi hx).1 r hrx
  · intro a b hf' hp
    have ht : 0 < ratOf h hf' := (Q.pos_iff _).mpr (Num.pos hp)
    exact union_approx h had hc hf hr ha ht

end Regularity

theorem regular_borel (h : M ⊨ zf) (had : internalAD M) (hc : FiniteContent h)
    {X : M} (hx : borel X) : regular X := by
  obtain ⟨C, hC⟩ := zf_binaryCarrier h
  obtain ⟨P, hP⟩ := zf_power h C
  have hd : (Set.univ : Set M).Definable₁ L {A | borel A ∧ regular A} :=
    parameters (M := M) (n := 0) (k := 1)
      (dand (dborel (Sum.inr 0 : Fin 0 ⊕ Fin 1))
        (dregular (Sum.inr 0 : Fin 0 ⊕ Fin 1))) Fin.elim0
  obtain ⟨D, hD⟩ := zf_separation h P hd
  have hm (A : M) : mem A D ↔ borel A ∧ regular A :=
    (hD A).trans ⟨And.right, fun ha =>
      ⟨(hP A).mpr (fun r hr => (hC r).mpr (ha.1.1 r hr)), ha⟩⟩
  have hs : cylinderSigma D := by
    refine ⟨fun A ha => ((hm A).mp ha).1.1, ?_, ?_, ?_⟩
    · intro r n hr hn
      obtain ⟨A, hcy, _, hb, ho, hcl⟩ := zf_cylinder_clopen h hr hn
      exact ⟨A, (hm A).mpr ⟨hb, Regularity.clopen h hc ho hcl⟩, hcy⟩
    · intro A ha
      obtain ⟨hba, hra⟩ := (hm A).mp ha
      obtain ⟨B, hbb, hout⟩ := zf_borel_complement h hba
      exact ⟨B, (hm B).mpr ⟨hbb, Regularity.complement hra hout⟩, hout⟩
    · intro F hf
      have hall (i A : M) (ha : app F i A) : borel A ∧ regular A := by
        obtain ⟨_, _, gf⟩ := hf
        exact (hm A).mp (app_typed gf ha).2
      obtain ⟨A, hb, hu⟩ := zf_borel_union h hf (fun i B _ ha => (hall i B ha).1)
      have hr := Regularity.countable_union h had hc hf (fun i B _ ha => (hall i B ha).2) hu
      exact ⟨A, (hm A).mpr ⟨hb, hr⟩, hu⟩
  exact ((hm X).mp (hx.2 D hs)).2

end IU822Internal.Fair
