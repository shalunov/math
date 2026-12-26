import IU822FairDefs

/-!
Simultaneous open approximations for the fair-coin construction.
For each internal index choose a single binary record of the open cover
and its open error. The game-based real choice principle gives one graph
of records in the model. Replacement recovers the two open sequences.
-/
namespace IU822Internal.Fair
open FirstOrder FirstOrder.Language Code DiagProb Budget
universe u
variable {M : Type u} [L.Structure M]

namespace ApproxChoice

def denominator (d i t : M) : Prop :=
  ∃ j k s, succ i j ∧ succ j k ∧ mul d j s ∧ mul s k t

def atIndex (F d o i U E : M) : Prop :=
  ∃ X t V, app F i X ∧ denominator d i t ∧ separates X U V ∧ meet2 U V E ∧ cap E o t

def record (z U E : M) : Prop :=
  openCantor U ∧ openCantor E ∧ ∃ a b, interleave z a b ∧ closeCode U a ∧ closeCode E b

def candidate (F d o i z : M) : Prop :=
  ∃ U E, record z U E ∧ atIndex F d o i U E

def left (S i U : M) : Prop := ∃ z E, app S i z ∧ record z U E

def right (S i E : M) : Prop := ∃ z U, app S i z ∧ record z U E

theorem ddenominator {α : Type} (d i t : α) :
    Expressible (M := M) (fun v => denominator (v d) (v i) (v t)) :=
  dex (dex (dex (dand (dsucc (.inl (.inl (.inl i))) (.inl (.inl (.inr ()))))
    (dand (dsucc (.inl (.inl (.inr ()))) (.inl (.inr ())))
      (dand (dmul (.inl (.inl (.inl d))) (.inl (.inl (.inr ()))) (.inr ()))
        (dmul (.inr ()) (.inl (.inr ())) (.inl (.inl (.inl t)))))))))

theorem datIndex {α : Type} (F d o i U E : α) :
    Expressible (M := M) (fun v => atIndex (v F) (v d) (v o) (v i) (v U) (v E)) :=
  dex (dex (dex (dand
    (dapp (.inl (.inl (.inl F))) (.inl (.inl (.inl i))) (.inl (.inl (.inr ()))))
    (dand (ddenominator (.inl (.inl (.inl d))) (.inl (.inl (.inl i))) (.inl (.inr ())))
      (dand (dseparates (.inl (.inl (.inr ()))) (.inl (.inl (.inl U))) (.inr ()))
        (dand (dmeet2 (.inl (.inl (.inl U))) (.inr ()) (.inl (.inl (.inl E))))
          (dcap (.inl (.inl (.inl E))) (.inl (.inl (.inl o))) (.inl (.inr ())))))))))

theorem drecord {α : Type} (z U E : α) :
    Expressible (M := M) (fun v => record (v z) (v U) (v E)) :=
  dand (dopenCantor U) (dand (dopenCantor E) (dex (dex (dand
    (dinterleave (.inl (.inl z)) (.inl (.inr ())) (.inr ()))
    (dand (dcloseCode (.inl (.inl U)) (.inl (.inr ())))
      (dcloseCode (.inl (.inl E)) (.inr ())))))))

theorem dcandidate {α : Type} (F d o i z : α) :
    Expressible (M := M) (fun v => candidate (v F) (v d) (v o) (v i) (v z)) :=
  dex (dex (dand (drecord (.inl (.inl z)) (.inl (.inr ())) (.inr ()))
    (datIndex (.inl (.inl F)) (.inl (.inl d)) (.inl (.inl o)) (.inl (.inl i))
      (.inl (.inr ())) (.inr ()))))

theorem drow {α : Type} (F d o p : α) :
    Expressible (M := M) (fun v => ∃ i z, orderedPair (v p) i z ∧ nat i ∧
      candidate (v F) (v d) (v o) i z) :=
  dex (dex (dand (dorderedPair (.inl (.inl p)) (.inl (.inr ())) (.inr ()))
    (dand (dnat (.inl (.inr ())))
      (dcandidate (.inl (.inl F)) (.inl (.inl d)) (.inl (.inl o)) (.inl (.inr ())) (.inr ())))))

theorem dleft {α : Type} (S i U : α) :
    Expressible (M := M) (fun v => left (v S) (v i) (v U)) :=
  dex (dex (dand (dapp (.inl (.inl S)) (.inl (.inl i)) (.inl (.inr ())))
    (drecord (.inl (.inr ())) (.inl (.inl U)) (.inr ()))))

theorem dright {α : Type} (S i E : α) :
    Expressible (M := M) (fun v => right (v S) (v i) (v E)) :=
  dex (dex (dand (dapp (.inl (.inl S)) (.inl (.inl i)) (.inl (.inr ())))
    (drecord (.inl (.inr ())) (.inr ()) (.inl (.inl E)))))

theorem dleftGraph {α : Type} (S i p : α) :
    Expressible (M := M) (fun v => ∃ U, orderedPair (v p) (v i) U ∧ left (v S) (v i) U) :=
  dex (dand (dorderedPair (.inl p) (.inl i) (.inr ())) (dleft (.inl S) (.inl i) (.inr ())))

theorem drightGraph {α : Type} (S i p : α) :
    Expressible (M := M) (fun v => ∃ E, orderedPair (v p) (v i) E ∧ right (v S) (v i) E) :=
  dex (dand (dorderedPair (.inl p) (.inl i) (.inr ())) (dright (.inl S) (.inl i) (.inr ())))

theorem denominator.fee {h : M ⊨ zf} {d : Num h} (hd : 0 < d) (i : Num h) :
    denominator d.val i.val (Q.fee hd i).b.val :=
  ⟨i.next.val, i.next.next.val, (d * i.next).val, i.is_next, i.next.is_next,
    d.muls i.next, (d * i.next).muls i.next.next⟩

theorem denominator.unique (h : M ⊨ zf) {d i t t' : M}
    (ht : denominator d i t) (ht' : denominator d i t') : t = t' := by
  obtain ⟨j, k, s, hj, hk, hs, hu⟩ := ht
  obtain ⟨j', k', s', hj', hk', hs', hu'⟩ := ht'
  have ej := zf_succ_unique h hj' hj
  subst j'
  have ek := zf_succ_unique h hk' hk
  have es := zf_mul_unique h hs' hs
  subst k' s'
  exact zf_mul_unique h hu hu'

theorem record.exists_of (h : M ⊨ zf) {U E : M} (hu : openCantor U) (he : openCantor E) :
    ∃ z, record z U E := by
  obtain ⟨a, ha⟩ := closeCode.exists_of h hu
  obtain ⟨b, hb⟩ := closeCode.exists_of h he
  have hba : binary a := by obtain ⟨_, _, _, hba, _⟩ := ha; exact hba
  have hbb : binary b := by obtain ⟨_, _, _, hbb, _⟩ := hb; exact hbb
  obtain ⟨z, hz⟩ := zf_interleave h hba hbb
  exact ⟨z, hu, he, a, b, hz, ha, hb⟩

theorem record.unique (h : M ⊨ zf) {z U E V A : M} (hu : record z U E) (hv : record z V A) :
    U = V ∧ E = A := by
  obtain ⟨hu, he, a, b, hz, ha, hb⟩ := hu
  obtain ⟨hv, hw, a', b', hz', ha', hb'⟩ := hv
  have ea := (hz.readsI_iff h hz'.2.1).mp ((hz'.readsI_iff h hz'.2.1).mpr rfl)
  have eb := (hz.readsII_iff h hz'.2.2.1).mp ((hz'.readsII_iff h hz'.2.2.1).mpr rfl)
  subst a' b'
  exact ⟨ha.unique h hu hv ha', hb.unique h he hw hb'⟩

theorem candidate.binary {F d o i z : M} (hz : candidate F d o i z) :
    IU822Internal.binary z := by
  obtain ⟨_, _, ⟨_, _, _, _, hj, _⟩, _⟩ := hz
  exact hj.1

theorem candidates (h : M ⊨ zf) (F d o : M) :
    ∃ R, ∀ i z, app R i z ↔ nat i ∧ candidate F d o i z := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨C, hc⟩ := zf_binaryCarrier h
  obtain ⟨D, hd⟩ := zf_productBound h w C
  have hdef : (Set.univ : Set M).Definable₁ L
      {p | ∃ i z, orderedPair p i z ∧ nat i ∧ candidate F d o i z} :=
    parameters (M := M) (n := 3) (k := 1)
      (drow (α := Fin 3 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inr 0)) ![F,d,o]
  obtain ⟨R, hR⟩ := zf_separation h D hdef
  refine ⟨R, fun i z => ⟨?_, ?_⟩⟩
  · rintro ⟨p, hp, hm⟩
    obtain ⟨_, i', z', hp', hi, hz⟩ := (hR p).mp hm
    obtain ⟨rfl, rfl⟩ := orderedPair_inj hp hp'
    exact ⟨hi, hz⟩
  · rintro ⟨hi, hz⟩
    obtain ⟨p, hp⟩ := zf_orderedPair h i z
    exact ⟨p, hp, (hR p).mpr ⟨hd p i z ((hw.mem_iff i).mpr hi) ((hc z).mpr hz.binary) hp,
      i, z, hp, hi, hz⟩⟩

theorem project (h : M ⊨ zf) {S w C F d o : M} (hc : ∀ x, mem x C ↔ binary x)
    (gs : graph S w C) (hs : ∀ i z, app S i z → candidate F d o i z) :
    ∃ G J T, graph G w T ∧ graph J w T ∧
      ∀ i U E, app G i U → app J i E → openCantor U ∧ openCantor E ∧ atIndex F d o i U E := by
  obtain ⟨T, ht⟩ := zf_power h C
  have dl : (Set.univ : Set M).Definable₂ L {p | ∃ U, orderedPair p.2 p.1 U ∧ left S p.1 U} :=
    parameters (M := M) (n := 1) (k := 2)
      (dleftGraph (α := Fin 1 ⊕ Fin 2) (.inl 0) (.inr 0) (.inr 1)) ![S]
  have dr : (Set.univ : Set M).Definable₂ L {p | ∃ E, orderedPair p.2 p.1 E ∧ right S p.1 E} :=
    parameters (M := M) (n := 1) (k := 2)
      (drightGraph (α := Fin 1 ⊕ Fin 2) (.inl 0) (.inr 0) (.inr 1)) ![S]
  have lhs : ∀ i, mem i w → ∃! U, left S i U := by
    intro i hi
    obtain ⟨z, hz, _⟩ := gs.2 i hi
    obtain ⟨U, E, hr, _⟩ := hs i z hz
    refine ⟨U, ⟨z, E, hz, hr⟩, ?_⟩
    rintro V ⟨z', A, hz', hr'⟩
    have eq := app_unique gs hz' hz
    subst z'
    exact (hr'.unique h hr).1
  have rhs : ∀ i, mem i w → ∃! E, right S i E := by
    intro i hi
    obtain ⟨z, hz, _⟩ := gs.2 i hi
    obtain ⟨U, E, hr, _⟩ := hs i z hz
    refine ⟨E, ⟨z, U, hz, hr⟩, ?_⟩
    rintro A ⟨z', V, hz', hr'⟩
    have eq := app_unique gs hz' hz
    subst z'
    exact (hr'.unique h hr).2
  have subT {U : M} (hu : openCantor U) : mem U T :=
    (ht U).mpr (fun x hx => (hc x).mpr (hu.1 x hx))
  obtain ⟨G, gg, eg⟩ := CodeChoice.replaceGraph h w T (left S) dl lhs (by
    rintro _ _ _ ⟨_, _, _, hr⟩
    exact subT hr.1)
  obtain ⟨J, gj, ej⟩ := CodeChoice.replaceGraph h w T (right S) dr rhs (by
    rintro _ _ _ ⟨_, _, _, hr⟩
    exact subT hr.2.1)
  refine ⟨G, J, T, gg, gj, fun i U E hu he => ?_⟩
  have hi := (app_typed gg hu).1
  obtain ⟨z, hz, _⟩ := gs.2 i hi
  obtain ⟨V, A, hr, ha⟩ := hs i z hz
  have eu := (lhs i hi).unique ((eg i U hi).mp hu) (y₂ := V) ⟨z, A, hz, hr⟩
  have ee := (rhs i hi).unique ((ej i E hi).mp he) (y₂ := A) ⟨z, V, hz, hr⟩
  subst V A
  exact ⟨hr.1, hr.2.1, ha⟩

theorem available (h : M ⊨ zf) {F X : M} {d : Num h} (hd : 0 < d)
    (i : Num h) (ha : app F i.val X) (hr : regular X) :
    ∃ z, candidate F d.val (1 : Num h).val i.val z := by
  have hp := Num.nz ((Q.pos_iff _).mp (Q.fee_pos hd i))
  obtain ⟨U, V, hsep, E, hmeet, hcap⟩ :=
    hr.2 _ _ (Q.fee hd i).frac hp
  obtain ⟨E', he', hmeet'⟩ := open_inter h hsep.1 hsep.2.1
  have eq := zf_extensionality h E' E (fun r => (hmeet' r).trans (hmeet r).symm)
  subst E'
  obtain ⟨z, hz⟩ := record.exists_of h hsep.1 he'
  exact ⟨z, U, E, hz, X, (Q.fee hd i).b.val, V, ha, denominator.fee hd i, hsep, hmeet, hcap⟩

end ApproxChoice

open ApproxChoice

theorem ad_approx_seq (h : M ⊨ zf) (had : internalAD M) {F D : M} (hf : sequenceIn F D)
    (hr : ∀ i X, nat i → app F i X → regular X) {d : Num h} (hd : 0 < d) :
    ∃ G Z J T, sequenceIn G Z ∧ sequenceIn J T ∧
      ∀ (i : Num h) X U E, app F i.val X → app G i.val U → app J i.val E →
        openCantor U ∧ openCantor E ∧ sub X U ∧
        (∀ r, mem r U → ¬mem r X → mem r E) ∧ capQ E (Q.fee hd i) := by
  obtain ⟨R, hR⟩ := candidates h F d.val (1 : Num h).val
  have ht : ∀ n, nat n → ∃ z, binary z ∧ app R n z := by
    intro n hn
    obtain ⟨X, hX⟩ := MeasureLimits.read hf hn
    obtain ⟨z, hz⟩ := available h hd ⟨n, hn⟩ hX (hr n X hn hX)
    exact ⟨z, hz.binary, (hR n z).mpr ⟨hn, hz⟩⟩
  obtain ⟨S, w, C, hw, hc, gs, hs⟩ := ad_realChoice h had ht
  obtain ⟨G, J, T, gg, gj, hall⟩ :=
    project h hc gs (fun i z ha => ((hR i z).mp (hs i z ha)).2)
  refine ⟨G, T, J, T, ⟨w, hw, gg⟩, ⟨w, hw, gj⟩, fun i X U E hx hu he => ?_⟩
  obtain ⟨ho, heo, X', t, V, hx', ht', hsep, hmeet, hcap⟩ := hall i.val U E hu he
  obtain ⟨_, _, gf⟩ := hf
  have ex := app_unique gf hx' hx
  have et := ht'.unique h (denominator.fee hd i)
  subst X' t
  exact ⟨ho, heo, hsep.2.2.1, fun r hr' hn =>
    (hmeet r).mpr ⟨hr', hsep.2.2.2 r (ho.1 r hr') hn⟩, hcap⟩

end IU822Internal.Fair
