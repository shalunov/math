import IU822Direct
import IU822Baire
import IU822Maximal

/-!
Internally finite clopen bans. At stage i we take the cylinders with
codes below i which are contained in the given open set. The finite list
of codes is constructed by induction in the model. A bound on the range
of two internal lists lets us use the same construction for their union.
-/
namespace IU822Internal
open FirstOrder FirstOrder.Language Code DiagProb StrategyCoding DenseChoice
universe u
variable {M : Type u} [L.Structure M]

namespace ClopenBans

def enters (k x : M) : Prop := ∃ p n, enc p k ∧ prefixOf x p n

def listed (t l B : M) : Prop :=
  history t l ∧ ∀ x, mem x B ↔ binary x ∧ ∃ i k, mem i l ∧ app t i k ∧ enters k x

theorem hits_iff (h : M ⊨ zf) {q t l : M} (he : enc t q) (ht : history t l) (x : M) :
    hits q x ↔ ∃ i k, mem i l ∧ app t i k ∧ enters k x := by
  constructor
  · rintro ⟨t', l', i, k, p, n, he', ht', hi, ha, hp, hx⟩
    have et := he'.inj h he
    subst t'
    have el := history_length h ht' ht
    subst l'
    exact ⟨i, k, hi, ha, p, n, hp, hx⟩
  · rintro ⟨i, k, hi, ha, p, n, hp, hx⟩
    exact ⟨t, l, i, k, p, n, he, ht, hi, ha, hp, hx⟩

theorem listed.code (h : M ⊨ zf) {t l B : M} (ht : listed t l B)
    (ho : openCantor B) (hc : closedCantor B) : ∃ q, nat q ∧ banCode q B := by
  obtain ⟨q, hq, _⟩ := enc_total h ht.1
  exact ⟨q, hq.nat, ho, hc, fun x =>
    (ht.2 x).trans (and_congr Iff.rfl (hits_iff h hq ht.1 x).symm)⟩

theorem listed_empty (h : M ⊨ zf) {e : M} (he : zero e) : listed e e e := by
  obtain ⟨w, hw⟩ := zf_omega h
  refine ⟨⟨w, hw, hw.1.mem_zero h he, fun p hp => (he p hp).elim,
    fun i hi => (he i hi).elim⟩, fun x => ⟨fun hx => (he x hx).elim, ?_⟩⟩
  rintro ⟨_, i, _, hi, _⟩
  exact (he i hi).elim

theorem list_of_code (h : M ⊨ zf) {q B : M} (hb : banCode q B) : ∃ t l, listed t l B := by
  by_cases he : zero B
  · exact ⟨B, B, listed_empty h he⟩
  · obtain ⟨x, hx⟩ := not_forall.mp he
    obtain ⟨t, l, _, _, _, _, ht, hl, _⟩ := ((hb.2.2 x).mp (Classical.byContradiction hx)).2
    exact ⟨t, l, hl, fun y =>
      (hb.2.2 y).trans (and_congr Iff.rfl (hits_iff h ht hl y))⟩

theorem listed.append (h : M ⊨ zf) {t l B k C D : M} (ht : listed t l B) (hk : nat k)
    (hc : ∀ x, mem x C ↔ binary x ∧ enters k x)
    (hd : ∀ x, mem x D ↔ mem x B ∨ mem x C) : ∃ u m, listed u m D := by
  obtain ⟨⟨w, hw, hl, gt⟩, hb⟩ := ht
  obtain ⟨m, hm⟩ := zf_succ h l
  obtain ⟨u, gu, hu, keep⟩ := gt.extend h hm ((hw.mem_iff k).mpr hk)
  refine ⟨u, m, ⟨w, hw, hw.1.mem_succ h hl hm, gu⟩, fun x => (hd x).trans ⟨?_, ?_⟩⟩
  · rintro (hx | hx)
    · obtain ⟨hx', i, a, hi, ha, hx''⟩ := (hb x).mp hx
      exact ⟨hx', i, a, (hm i).mpr (.inl hi), keep _ _ ha, hx''⟩
    · exact ⟨((hc x).mp hx).1, l, k, hm.self, hu, ((hc x).mp hx).2⟩
  · rintro ⟨hx, i, a, hi, ha, hx'⟩
    rcases (hm i).mp hi with hil | rfl
    · exact .inl ((hb x).mpr ⟨hx, i, a, hil, (graph.mono_agreement gt gu keep hil a).mpr ha, hx'⟩)
    · have ea := app_unique gu ha hu
      subst a
      exact .inr ((hc x).mpr ⟨hx, hx'⟩)

theorem clopen_union (h : M ⊨ zf) {B C : M}
    (hb : borel B) (hbo : openCantor B) (hbc : closedCantor B)
    (hc : borel C) (hco : openCantor C) (hcc : closedCantor C) :
    ∃ D, borel D ∧ openCantor D ∧ closedCantor D ∧
      ∀ x, mem x D ↔ mem x B ∨ mem x C := by
  obtain ⟨e, he⟩ := zf_empty h
  obtain ⟨o, ho⟩ := zf_succ h e
  obtain ⟨F, Y, hf, hb', hp⟩ := Maximal.pad_sequence h he ho hb hc
  obtain ⟨D, hd, hu⟩ := zf_borel_union h hf hb'
  have hun := Maximal.pad_union h he ho hp hu
  refine ⟨D, hd, ⟨hd.1, ?_⟩, ⟨hd.1, ?_⟩, hun⟩
  · intro r hr
    rcases (hun r).mp hr with hbr | hcr
    · obtain ⟨n, hn, hall⟩ := hbo.2 r hbr
      exact ⟨n, hn, fun x hx ha => (hun x).mpr (.inl (hall x hx ha))⟩
    · obtain ⟨n, hn, hall⟩ := hco.2 r hcr
      exact ⟨n, hn, fun x hx ha => (hun x).mpr (.inr (hall x hx ha))⟩
  · intro r hr hmiss
    obtain ⟨n, hn, hn'⟩ := hbc.2 r hr (fun hx => hmiss ((hun r).mpr (.inl hx)))
    obtain ⟨m, hm, hm'⟩ := hcc.2 r hr (fun hx => hmiss ((hun r).mpr (.inr hx)))
    obtain ⟨l, hl, hnl, hml⟩ := DenseChoice.above h hn hm
    refine ⟨l, hl, fun x hx ha hd' => ?_⟩
    exact ((hun x).mp hd').elim
      (hn' x hx (agrees_shorten ha (hl.transitive h n · hnl)))
      (hm' x hx (agrees_shorten ha (hl.transitive h m · hml)))

def inside (U k x : M) : Prop :=
  ∃ p n, enc p k ∧ prefixOf x p n ∧ settles U p n

def stage (U i B : M) : Prop :=
  ∀ x, mem x B ↔ binary x ∧ ∃ k, mem k i ∧ inside U k x

theorem dinside {α : Type} (U k x : α) :
    Expressible (M := M) (fun v => inside (v U) (v k) (v x)) :=
  dex (dex (dand (denc (.inl (.inr ())) (.inl (.inl k)))
    (dand (dprefixOf (.inl (.inl x)) (.inl (.inr ())) (.inr ()))
      (dsettles (.inl (.inl U)) (.inl (.inr ())) (.inr ())))))

theorem dstage {α : Type} (U i B : α) :
    Expressible (M := M) (fun v => stage (v U) (v i) (v B)) :=
  dall (diff (dmem (.inr ()) (.inl B)) (dand (dbinary (.inr ()))
    (dex (dand (dmem (.inr ()) (.inl (.inl i)))
      (dinside (.inl (.inl U)) (.inr ()) (.inl (.inr ())))))))

theorem inside.cylinder_eq (h : M ⊨ zf) {U k r : M} (hx : inside U k r) (hr : binary r) :
    ∃ C, borel C ∧ openCantor C ∧ closedCantor C ∧
      (∀ x, mem x C ↔ binary x ∧ enters k x) ∧
      (∀ x, mem x C ↔ binary x ∧ inside U k x) := by
  obtain ⟨p, n, hp, hpr, hset⟩ := hx
  have hn : nat n := by
    obtain ⟨w, hw, hnm, _⟩ := hpr.1
    exact ⟨w, hw, hnm⟩
  obtain ⟨C, hc, _, hb, ho, hcl⟩ := zf_cylinder_clopen h hr hn
  have hfill (x : M) (ha : agrees x r n) : prefixOf x p n :=
    ⟨hpr.1, agrees_trans hpr.2 (agrees_symm ha)⟩
  have he (x : M) (ha : enters k x) : agrees x r n := by
    obtain ⟨p', n', hp', hx'⟩ := ha
    have ep := hp'.inj h hp
    subst p'
    have en := history_length h hx'.1 hpr.1
    subst n'
    exact agrees_trans (agrees_symm hx'.2) hpr.2
  refine ⟨C, hb, ho, hcl, fun x => (hc x).trans (and_congr Iff.rfl ?_),
    fun x => (hc x).trans (and_congr Iff.rfl ?_)⟩
  · exact ⟨fun ha => ⟨p, n, hp, hfill x ha⟩, he x⟩
  · refine ⟨fun ha => ⟨p, n, hp, hfill x ha, hset⟩, ?_⟩
    rintro ⟨t, l, ht, hl, _⟩
    exact he x ⟨t, l, ht, hl⟩

end ClopenBans
open ClopenBans

theorem zf_emptyBan (h : M ⊨ zf) {e : M} (he : zero e) :
    ∃ q, nat q ∧ banCode q e := by
  have hs := (zf_borel_empty h he).1
  exact (listed_empty h he).code h ⟨hs, fun x hx => (he x hx).elim⟩
    ⟨hs, fun _ _ _ => ⟨e, he.nat h, fun x _ _ => he x⟩⟩

namespace ClopenBans

theorem stage.unique (h : M ⊨ zf) {U i B C : M} (hb : stage U i B) (hc : stage U i C) :
    B = C :=
  zf_extensionality h B C (fun x => (hb x).trans (hc x).symm)

theorem stage.subset {U i B : M} (hb : stage U i B) : sub B U := by
  intro x hx
  obtain ⟨hx', _, _, p, n, _, hp, hall⟩ := (hb x).mp hx
  exact hall x hx' hp

theorem stage.step {U i j B : M} (hb : stage U i B) (hij : succ i j) (x : M) :
    (binary x ∧ ∃ k, mem k j ∧ inside U k x) ↔ mem x B ∨ (binary x ∧ inside U i x) := by
  constructor
  · rintro ⟨hx, k, hk, ha⟩
    rcases (hij k).mp hk with hki | rfl
    · exact .inl ((hb x).mpr ⟨hx, k, hki, ha⟩)
    · exact .inr ⟨hx, ha⟩
  · rintro (hx | ⟨hx, ha⟩)
    · obtain ⟨hx', k, hk, ha⟩ := (hb x).mp hx
      exact ⟨hx', k, (hij k).mpr (.inl hk), ha⟩
    · exact ⟨hx, i, hij.self, ha⟩

theorem dstage_exists {α : Type} (U i : α) :
    Expressible (M := M) (fun v =>
      ∃ B q, stage (v U) (v i) B ∧ nat q ∧ borel B ∧ banCode q B) :=
  dex (dex (dand (dstage (.inl (.inl U)) (.inl (.inl i)) (.inl (.inr ())))
    (dand (dnat (.inr ())) (dand (dborel (.inl (.inr ())))
      (dbanCode (.inr ()) (.inl (.inr ())))))))

theorem stage_exists (h : M ⊨ zf) (U : M) :
    ∀ i, nat i → ∃ B q, stage U i B ∧ nat q ∧ borel B ∧ banCode q B := by
  have hd : (Set.univ : Set M).Definable₁ L
      {i | ∃ B q, stage U i B ∧ nat q ∧ borel B ∧ banCode q B} :=
    parameters (M := M) (n := 1) (k := 1)
      (dstage_exists (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![U]
  refine zf_induction h hd ?_ ?_
  · intro e he
    obtain ⟨q, hq, hban⟩ := zf_emptyBan h he
    refine ⟨e, q, fun x => ⟨fun hx => (he x hx).elim, ?_⟩, hq, zf_borel_empty h he, hban⟩
    rintro ⟨_, k, hk, _⟩
    exact (he k hk).elim
  · rintro i j hi ⟨B, q, hb, hq, hb', hban⟩ hij
    by_cases hex : ∃ r, binary r ∧ inside U i r
    · obtain ⟨r, hr, hir⟩ := hex
      obtain ⟨C, hc, hco, hcc, hcent, hcins⟩ := hir.cylinder_eq h hr
      obtain ⟨D, hd', hdo, hdc, hun⟩ := clopen_union h hb' hban.1 hban.2.1 hc hco hcc
      obtain ⟨t, l, ht⟩ := list_of_code h hban
      obtain ⟨u, m, hu⟩ := ht.append h hi hcent hun
      obtain ⟨q', hq', hban'⟩ := hu.code h hdo hdc
      exact ⟨D, q', fun x => (hun x).trans ((or_congr Iff.rfl (hcins x)).trans
        (hb.step hij x).symm), hq', hd', hban'⟩
    · refine ⟨B, q, fun x => Iff.trans ?_ (hb.step hij x).symm, hq, hb', hban⟩
      exact ⟨Or.inl, fun hx => hx.elim id (fun hh => (hex ⟨x, hh⟩).elim)⟩

theorem stage_coded (h : M ⊨ zf) {U i B : M} (hi : nat i) (hb : stage U i B) :
    borel B ∧ ∃ q, nat q ∧ banCode q B := by
  obtain ⟨C, q, hc, hq, hc', hban⟩ := stage_exists h U i hi
  have e := hc.unique h hb
  subst C
  exact ⟨hc', q, hq, hban⟩

theorem dstage_graph {α : Type} (U i p : α) :
    Expressible (M := M) (fun v =>
      ∃ B, orderedPair (v p) (v i) B ∧ stage (v U) (v i) B) :=
  dex (dand (dorderedPair (.inl p) (.inl i) (.inr ()))
    (dstage (.inl U) (.inl i) (.inr ())))

theorem stage_graph (h : M ⊨ zf) (U : M) :
    ∃ F D, sequenceIn F D ∧ ∀ i B, nat i → (app F i B ↔ stage U i B) := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨D, hD, _⟩ := zf_borelFamily h
  have hd : (Set.univ : Set M).Definable₂ L
      {p | ∃ B, orderedPair p.2 p.1 B ∧ stage U p.1 B} :=
    parameters (M := M) (n := 1) (k := 2)
      (dstage_graph (α := Fin 1 ⊕ Fin 2) (.inl 0) (.inr 0) (.inr 1)) ![U]
  have ht : ∀ i, mem i w → ∃! B, stage U i B := by
    intro i hi
    obtain ⟨B, _, hb, _⟩ := stage_exists h U i ((hw.mem_iff i).mp hi)
    exact ⟨B, hb, fun _ hc => stage.unique h hc hb⟩
  obtain ⟨F, hf, he⟩ := CodeChoice.replaceGraph h w D (stage U) hd ht
    (fun i B hi hb => (hD.2 B).mpr (stage_coded h ((hw.mem_iff i).mp hi) hb).1)
  exact ⟨F, D, ⟨w, hw, hf⟩, fun i B hi => he i B ((hw.mem_iff i).mpr hi)⟩

end ClopenBans

theorem DiagProb.openCantor.exhaust (h : M ⊨ zf) {U : M} (hu : openCantor U) :
    ∃ F D, sequenceIn F D ∧
      (∀ i B, nat i → app F i B → borel B) ∧
      (∀ i j B C, nat i → succ i j → app F i B → app F j C → sub B C) ∧
      unionOf F U ∧
      ∀ i B, nat i → app F i B → sub B U ∧ ∃ q, nat q ∧ banCode q B := by
  obtain ⟨F, D, hf, he⟩ := stage_graph h U
  refine ⟨F, D, hf, fun i B hi ha => (stage_coded h hi ((he i B hi).mp ha)).1,
    ?_, ?_, ?_⟩
  · intro i j B C hi hij hb hc x hx
    exact ((he j C (hi.succ h hij)).mp hc x).mpr
      ((((he i B hi).mp hb).step hij x).mpr (.inl hx))
  · intro r
    constructor
    · intro hr
      obtain ⟨n, hn, hall⟩ := hu.2 r hr
      obtain ⟨p, hp, _⟩ := zf_playPrefix h ((hu.1 r hr).baire h) hn
      obtain ⟨k, hk, _⟩ := enc_total h hp.1
      obtain ⟨i, hi⟩ := zf_succ h k
      have hni := hk.nat.succ h hi
      obtain ⟨B, _, hb, _⟩ := stage_exists h U i hni
      refine ⟨i, B, hni, (he i B hni).mpr hb, (hb r).mpr
        ⟨hu.1 r hr, k, hi.self, p, n, hk, hp, ?_⟩⟩
      exact fun y hy hpy => hall y hy (agrees_trans (agrees_symm hpy.2) hp.2)
    · rintro ⟨i, B, hi, ha, hr⟩
      exact ((he i B hi).mp ha).subset r hr
  · intro i B hi ha
    have hb := (he i B hi).mp ha
    exact ⟨hb.subset, (stage_coded h hi hb).2⟩

theorem DiagProb.openCantor.borel (h : M ⊨ zf) {U : M} (hu : openCantor U) : borel U := by
  obtain ⟨F, D, hf, hb, _, hun, _⟩ := hu.exhaust h
  obtain ⟨V, hv, hun'⟩ := zf_borel_union h hf hb
  have e := zf_extensionality h V U (fun r => (hun' r).trans (hun r).symm)
  exact e ▸ hv

namespace ClopenBans

def bounded (t i : M) : Prop :=
  ∃ k, nat k ∧ ∀ j a, mem j i → app t j a → mem a k

theorem dbounded {α : Type} (t i : α) :
    Expressible (M := M) (fun v => bounded (v t) (v i)) :=
  dex (dand (dnat (.inr ())) (dall (dall
    (dimp (dmem (.inl (.inr ())) (.inl (.inl (.inl i))))
      (dimp (dapp (.inl (.inl (.inl t))) (.inl (.inr ())) (.inr ()))
        (dmem (.inr ()) (.inl (.inl (.inr ())))))))))

theorem bounded_list (h : M ⊨ zf) {t l : M} (ht : history t l) : bounded t l := by
  obtain ⟨w, hw, hl, gt⟩ := ht
  have hd : (Set.univ : Set M).Definable₁ L {i | bounded t i} :=
    parameters (M := M) (n := 1) (k := 1)
      (dbounded (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![t]
  refine zf_induction h hd ?_ ?_ l ((hw.mem_iff l).mp hl)
  · exact fun e he => ⟨e, he.nat h, fun j _ hj => (he j hj).elim⟩
  · rintro i i' _ ⟨k, hk, hall⟩ hii'
    by_cases hi : mem i l
    · obtain ⟨a, ha, _⟩ := gt.2 i hi
      obtain ⟨m, hm, hkm, ham⟩ := DenseChoice.above h hk
        ((hw.mem_iff a).mp (app_typed gt ha).2)
      refine ⟨m, hm, fun j b hj hb => ?_⟩
      rcases (hii' j).mp hj with hji | rfl
      · exact hm.transitive h k b hkm (hall j b hji hb)
      · exact app_unique gt ha hb ▸ ham
    · refine ⟨k, hk, fun j b hj hb => ?_⟩
      rcases (hii' j).mp hj with hji | rfl
      · exact hall j b hji hb
      · exact (hi (app_typed gt hb).1).elim

theorem bounded_cover (h : M ⊨ zf) {q B U : M} (hb : banCode q B) (hsub : sub B U) :
    ∃ i, nat i ∧ ∀ x, mem x B → ∃ k, mem k i ∧ inside U k x := by
  obtain ⟨t, l, ht⟩ := list_of_code h hb
  obtain ⟨i, hi, hall⟩ := bounded_list h ht.1
  refine ⟨i, hi, fun x hx => ?_⟩
  obtain ⟨_, j, k, hj, ha, p, n, hp, hpx⟩ := (ht.2 x).mp hx
  exact ⟨k, hall j k hj ha, p, n, hp, hpx, fun y hy hpy =>
    hsub y ((ht.2 y).mpr ⟨hy, j, k, hj, ha, p, n, hp, hpy⟩)⟩

end ClopenBans

theorem banCode.union_of (h : M ⊨ zf) {p q B C U : M}
    (hb : banCode p B) (hc : banCode q C)
    (hu : ∀ x, mem x U ↔ mem x B ∨ mem x C) :
    borel U ∧ ∃ k, nat k ∧ banCode k U := by
  obtain ⟨i, hi, hB⟩ := bounded_cover h hb (U := U) (fun x hx => (hu x).mpr (.inl hx))
  obtain ⟨j, hj, hC⟩ := bounded_cover h hc (U := U) (fun x hx => (hu x).mpr (.inr hx))
  obtain ⟨l, hl, hil, hjl⟩ := DenseChoice.above h hi hj
  obtain ⟨D, _, hd, _⟩ := stage_exists h U l hl
  have eq : U = D := by
    refine zf_extensionality h U D (fun x => ⟨?_, hd.subset x⟩)
    intro hx
    rcases (hu x).mp hx with hxB | hxC
    · obtain ⟨k, hk, hin⟩ := hB x hxB
      exact (hd x).mpr ⟨hb.1.1 x hxB, k, hl.transitive h i k hil hk, hin⟩
    · obtain ⟨k, hk, hin⟩ := hC x hxC
      exact (hd x).mpr ⟨hc.1.1 x hxC, k, hl.transitive h j k hjl hk, hin⟩
  exact eq.symm ▸ stage_coded h hl hd

theorem banCode.union (h : M ⊨ zf) {p q B C : M} (hb : banCode p B) (hc : banCode q C) :
    ∃ k U, nat k ∧ borel U ∧ banCode k U ∧
      ∀ x, mem x U ↔ mem x B ∨ mem x C := by
  obtain ⟨P, hp⟩ := zf_pairing h B C
  obtain ⟨U, hu⟩ := zf_union h P
  have hun : ∀ x, mem x U ↔ mem x B ∨ mem x C := by
    intro x
    refine (hu x).trans ⟨?_, ?_⟩
    · rintro ⟨Y, hy, hx⟩
      rcases (hp Y).mp hy with rfl | rfl
      · exact .inl hx
      · exact .inr hx
    · rintro (hx | hx)
      · exact ⟨B, (hp B).mpr (.inl rfl), hx⟩
      · exact ⟨C, (hp C).mpr (.inr rfl), hx⟩
  obtain ⟨hu', k, hk, hban⟩ := hb.union_of h hc hun
  exact ⟨k, U, hk, hu', hban, hun⟩

end IU822Internal
