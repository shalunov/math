import IU822Internal

/-!
Compactness for the fair-coin construction. A bad cylinder has points of C
outside every initial segment of the open cover. Playing the definable
leftmost bad successor rule against itself gives an internal binary real.
The cylinder at each internal natural length is bad, contradicting either
closedness of C or openness of a member covering that real.
-/
namespace IU822Internal.Fair
open FirstOrder FirstOrder.Language Code DiagProb
universe u
variable {M : Type u} [L.Structure M]

theorem depth (h : M ⊨ zf) {q C : M} (hc : banCode q C) :
    ∃ n, nat n ∧ ∀ x y, binary x → binary y → agrees x y n → (mem x C ↔ mem y C) := by
  obtain ⟨n, hn, hall⟩ := Batches.modulus h hc
  exact ⟨n, hn, fun x y hx hy ha => ⟨fun hm => hall x y hm hy (agrees_symm ha),
    fun hm => hall y x hm hx ha⟩⟩

namespace Branch

def covered (F n r : M) : Prop :=
  ∃ i U, mem i n ∧ app F i U ∧ mem r U

def bad (C F z i : M) : Prop :=
  ∀ n, nat n → ∃ r, mem r C ∧ agrees r z i ∧ ¬covered F n r

def leftBad (C F p i : M) : Prop :=
  ∀ n, nat n → ∃ r, mem r C ∧ agrees r p i ∧ ¬covered F n r ∧
    ∃ a, app r i a ∧ zero a

def move (C F p b : M) : Prop :=
  bit b ∧ (zero b ↔ ∃ i, history p i ∧ leftBad C F p i)

theorem dcovered {α : Type} (F n r : α) :
    Expressible (M := M) (fun v => covered (v F) (v n) (v r)) :=
  dex (dex (dand (dmem (.inl (.inr ())) (.inl (.inl n)))
    (dand (dapp (.inl (.inl F)) (.inl (.inr ())) (.inr ()))
      (dmem (.inl (.inl r)) (.inr ())))))

theorem dbad {α : Type} (C F z i : α) :
    Expressible (M := M) (fun v => bad (v C) (v F) (v z) (v i)) :=
  dall (dimp (dnat (.inr ())) (dex (dand (dmem (.inr ()) (.inl (.inl C)))
    (dand (dagrees (.inr ()) (.inl (.inl z)) (.inl (.inl i)))
      (dnot (dcovered (.inl (.inl F)) (.inl (.inr ())) (.inr ())))))))

theorem dleftBad {α : Type} (C F p i : α) :
    Expressible (M := M) (fun v => leftBad (v C) (v F) (v p) (v i)) :=
  dall (dimp (dnat (.inr ())) (dex (dand (dmem (.inr ()) (.inl (.inl C)))
    (dand (dagrees (.inr ()) (.inl (.inl p)) (.inl (.inl i)))
      (dand (dnot (dcovered (.inl (.inl F)) (.inl (.inr ())) (.inr ())))
        (dex (dand (dapp (.inl (.inr ())) (.inl (.inl (.inl i))) (.inr ()))
          (dzero (.inr ())))))))))

theorem dmove {α : Type} (C F p b : α) :
    Expressible (M := M) (fun v => move (v C) (v F) (v p) (v b)) :=
  dand (dbit b) (diff (dzero b) (dex (dand (dhistory (.inl p) (.inr ()))
    (dleftBad (.inl C) (.inl F) (.inl p) (.inr ())))))

theorem dentry {α : Type} (C F p q : α) :
    Expressible (M := M) (fun v => ∃ b, orderedPair (v q) (v p) b ∧ move (v C) (v F) (v p) b) :=
  dex (dand (dorderedPair (.inl q) (.inl p) (.inr ()))
    (dmove (.inl C) (.inl F) (.inl p) (.inr ())))

theorem choose (h : M ⊨ zf) (C F p : M) : ∃! b, move C F p b := by
  obtain ⟨e, he⟩ := zf_empty h
  have hex : ∃ b, move C F p b := by
    by_cases hl : ∃ i, history p i ∧ leftBad C F p i
    · exact ⟨e, .inl he, fun _ => hl, fun _ => he⟩
    obtain ⟨o, ho⟩ := zf_succ h e
    exact ⟨o, .inr ⟨e, he, ho⟩, fun hz => (hz e ho.self).elim, fun hh => (hl hh).elim⟩
  obtain ⟨b, hb⟩ := hex
  exact ⟨b, hb, fun _ ha => bit.eq h ha.1 hb.1 (ha.2.trans hb.2.symm)⟩

theorem strategy_exists (h : M ⊨ zf) (C F : M) :
    ∃ s, strategy s ∧ ∀ p b, app s p b → move C F p b := by
  obtain ⟨H, hH⟩ := CodeChoice.histories h
  obtain ⟨w, hw⟩ := zf_omega h
  have hd : (Set.univ : Set M).Definable₂ L
      {q | ∃ b, orderedPair q.2 q.1 b ∧ move C F q.1 b} :=
    parameters (M := M) (n := 2) (k := 2)
      (dentry (α := Fin 2 ⊕ Fin 2) (.inl 0) (.inl 1) (.inr 0) (.inr 1)) ![C,F]
  obtain ⟨s, gs, es⟩ := CodeChoice.replaceGraph h H w (move C F) hd (fun p _ => choose h C F p)
    (fun _ _ _ hb => Oracle.bit_mem_omega h hw hb.1)
  exact ⟨s, ⟨w, H, hw, hH, gs⟩, fun p b ha => (es p b (app_typed gs ha).1).mp ha⟩

theorem branch (h : M ⊨ zf) (C F : M) :
    ∃ z, binary z ∧ ∀ i, nat i → ∃ p b, prefixOf z p i ∧ app z i b ∧ move C F p b := by
  obtain ⟨s, hs, he⟩ := strategy_exists h C F
  obtain ⟨z, hz, hi, hj⟩ := zf_play h hs hs
  have hall : ∀ i, nat i → ∃ p b, prefixOf z p i ∧ app z i b ∧ move C F p b := by
    intro i hin
    obtain ⟨p, b, hp, hpb, hb⟩ := DenseChoice.playAt h hi hj hin
    exact ⟨p, b, hp, hb, he p b hpb⟩
  obtain ⟨w, hw, gz⟩ := hz
  obtain ⟨t, ht⟩ := zf_isTwo h
  refine ⟨z, ⟨w, t, hw, ht, ⟨?_, gz.2⟩⟩, hall⟩
  intro q hq
  obtain ⟨i, a, hiw, _, hia⟩ := gz.1 q hq
  obtain ⟨_, b, _, hb, hm⟩ := hall i ((hw.mem_iff i).mp hiw)
  have e := app_unique gz hb (show app z i a from ⟨q, hia, hq⟩)
  subst b
  exact ⟨i, a, hiw, (ht a).mpr hm.1, hia⟩

theorem covered.mono (h : M ⊨ zf) {F n m r : M} (hcov : covered F n r) (hm : nat m)
    (hnm : mem n m) : covered F m r := by
  obtain ⟨i, U, hi, ha, hr⟩ := hcov
  exact ⟨i, U, hm.transitive h n i hnm hi, ha, hr⟩

theorem extend (h : M ⊨ zf) {r z i j b : M} (hr : binary r) (hz : binary z)
    (hij : succ i j) (ha : agrees r z i) (hrb : app r i b) (hzb : app z i b) :
    agrees r z j := by
  intro k hk a
  rcases (hij k).mp hk with hki | rfl
  · exact ha k hki a
  · exact CodeChoice.eq_move (hr.baire h) (hz.baire h) hrb hzb a

theorem bad.step (h : M ⊨ zf) {C F z i j p b : M} (hc : cantorSubset C) (hz : binary z)
    (hi : nat i) (hij : succ i j) (hp : prefixOf z p i) (hb : app z i b)
    (hm : move C F p b) (hbad : bad C F z i) : bad C F z j := by
  intro n hn
  by_cases hz' : zero b
  · obtain ⟨i', hi', hleft⟩ := hm.2.mp hz'
    have e := CodeChoice.length_unique h hi' hp.1
    subst i'
    obtain ⟨r, hr, ha, hmiss, a, hra, hza⟩ := hleft n hn
    have eb := zf_zero_unique h hza hz'
    subst a
    exact ⟨r, hr, extend h (hc r hr) hz hij (agrees_trans ha hp.2) hra hb, hmiss⟩
  · by_contra hnone
    apply hz'
    refine hm.2.mpr ⟨i, hp.1, fun l hl => ?_⟩
    obtain ⟨m, hm', hnm, hlm⟩ := DenseChoice.above h hn hl
    obtain ⟨r, hr, ha, hmiss⟩ := hbad m hm'
    have hr' := hc r hr
    obtain ⟨w, t, hw, ht, gr⟩ := hc r hr
    obtain ⟨a, hra, _⟩ := gr.2 i ((hw.mem_iff i).mpr hi)
    refine ⟨r, hr, agrees_trans ha (agrees_symm hp.2), fun hcov => hmiss (hcov.mono h hm' hlm),
      a, hra, ?_⟩
    by_contra hza
    have ea := bit.eq h ((ht a).mp (app_typed gr hra).2) hm.1
      ⟨fun h0 => (hza h0).elim, fun h0 => (hz' h0).elim⟩
    subst a
    exact hnone ⟨r, hr, extend h hr' hz hij ha hra hb, fun hcov => hmiss (hcov.mono h hm' hnm)⟩

end Branch

theorem compact (h : M ⊨ zf) {C F D : M} (hC : closedCantor C)
    (hf : sequenceIn F D) (hop : ∀ i U, nat i → app F i U → openCantor U)
    (hcover : ∀ r, mem r C → inUnion F r) :
    ∃ n, nat n ∧ ∀ r, mem r C → ∃ i U, mem i n ∧ app F i U ∧ mem r U := by
  by_contra hbad
  obtain ⟨z, hz, hbranch⟩ := Branch.branch h C F
  have hd : (Set.univ : Set M).Definable₁ L {i | Branch.bad C F z i} :=
    parameters (M := M) (n := 3) (k := 1)
      (Branch.dbad (α := Fin 3 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inr 0)) ![C,F,z]
  have hall : ∀ i, nat i → Branch.bad C F z i := by
    refine zf_induction h hd ?_ ?_
    · intro e he n hn
      by_contra hnone
      refine hbad ⟨n, hn, fun r hr => ?_⟩
      exact Classical.byContradiction
        (fun hmiss => hnone ⟨r, hr, fun j hj => (he j hj).elim, hmiss⟩)
    · intro i j hi ih hij
      obtain ⟨p, b, hp, hb, hm⟩ := hbranch i hi
      exact Branch.bad.step h hC.1 hz hi hij hp hb hm ih
  have hzc : mem z C := by
    by_contra hnot
    obtain ⟨i, hi, hdisj⟩ := hC.2 z hz hnot
    obtain ⟨r, hr, ha, _⟩ := hall i hi i hi
    exact hdisj r (hC.1 r hr) ha hr
  obtain ⟨i, U, _, ha, hzu⟩ := hcover z hzc
  obtain ⟨_, hw, gf⟩ := hf
  have hi := (hw.mem_iff i).mp (app_typed gf ha).1
  obtain ⟨n, hn, hinside⟩ := (hop i U hi ha).2 z hzu
  obtain ⟨j, hij⟩ := zf_succ h i
  obtain ⟨x, hx, hax, hmiss⟩ := hall n hn j (hi.succ h hij)
  exact hmiss ⟨i, U, hij.self, ha, hinside x (hC.1 x hx) hax⟩

theorem separate (h : M ⊨ zf) {C U : M} (hc : closedCantor C)
    (hu : openCantor U) (hs : sub C U) :
    ∃ q X, nat q ∧ banCode q X ∧ sub C X ∧ sub X U := by
  obtain ⟨F, D, hf, _, hinc, hun, hban⟩ := hu.exhaust h
  have hop (i X : M) (hi : nat i) (ha : app F i X) : openCantor X := by
    obtain ⟨_, _, _, hb⟩ := hban i X hi ha
    exact hb.1
  obtain ⟨n, hn, hall⟩ := compact h hc hf hop (fun r hr => (hun r).mp (hs r hr))
  obtain ⟨X, hx⟩ := MeasureLimits.read hf hn
  obtain ⟨hsu, q, hq, hb⟩ := hban n X hn hx
  refine ⟨q, X, hq, hb, fun r hr => ?_, hsu⟩
  obtain ⟨i, Y, hi, hy, hry⟩ := hall r hr
  exact MeasureLimits.ascending h hf hinc n hn i Y X hi hy hx r hry

theorem code (h : M ⊨ zf) {C : M} (ho : openCantor C) (hc : closedCantor C) :
    ∃ q, nat q ∧ banCode q C := by
  obtain ⟨q, X, hq, hx, hcx, hxc⟩ := separate h hc ho (fun _ hr => hr)
  have eq := zf_extensionality h X C fun r => ⟨hxc r, hcx r⟩
  exact ⟨q, hq, eq ▸ hx⟩

theorem partition (h : M ⊨ zf) {q C U V : M} (hc : banCode q C)
    (hu : openCantor U) (hv : openCantor V) (hcov : ∀ r, mem r C → mem r U ∨ mem r V) :
    ∃ p X t Y, nat p ∧ banCode p X ∧ nat t ∧ banCode t Y ∧ sub X U ∧ sub Y V ∧
      (∀ r, mem r X → ¬mem r Y) ∧ ∀ r, mem r C ↔ mem r X ∨ mem r Y := by
  obtain ⟨K, hk, hd⟩ := MeasureLimits.borel_diff h (hc.1.borel h) (hv.borel h)
  have hclosed : closedCantor K := by
    refine ⟨hk.1, fun r hr hmiss => ?_⟩
    by_cases hrc : mem r C
    · have hrv : mem r V := Classical.byContradiction
        (fun hn => hmiss ((hd r).mpr ⟨hrc, hn⟩))
      obtain ⟨i, hi, hall⟩ := hv.2 r hrv
      exact ⟨i, hi, fun x hx ha hmem => ((hd x).mp hmem).2 (hall x hx ha)⟩
    · obtain ⟨i, hi, hall⟩ := hc.2.1.2 r hr hrc
      exact ⟨i, hi, fun x hx ha hmem => hall x hx ha ((hd x).mp hmem).1⟩
  have hku : sub K U := fun r hr =>
    (hcov r ((hd r).mp hr).1).resolve_right ((hd r).mp hr).2
  obtain ⟨_, A, _, ha, hka, hau⟩ := separate h hclosed hu hku
  obtain ⟨t, Y, ht, _, hy, hdy⟩ := hc.diff h ha
  obtain ⟨p, X, hp, _, hx, hdx⟩ := hc.diff h hy
  refine ⟨p, X, t, Y, hp, hx, ht, hy, ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨hrc, hny⟩ := (hdx r).mp hr
    exact hau r (Classical.byContradiction (fun hn => hny ((hdy r).mpr ⟨hrc, hn⟩)))
  · intro r hr
    obtain ⟨hrc, hna⟩ := (hdy r).mp hr
    exact Classical.byContradiction (fun hn => hna (hka r ((hd r).mpr ⟨hrc, hn⟩)))
  · exact fun r hr => ((hdx r).mp hr).2
  · intro r
    exact ⟨fun hr => or_iff_not_imp_right.mpr (fun hn => (hdx r).mpr ⟨hr, hn⟩),
      fun hh => hh.elim (fun h1 => ((hdx r).mp h1).1) (fun h2 => ((hdy r).mp h2).1)⟩

end IU822Internal.Fair
