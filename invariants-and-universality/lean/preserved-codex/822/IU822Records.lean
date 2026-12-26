import IU822StrategyCode
import IU822RealChoice
import IU822Sentences

namespace IU822Internal
open StrategyCoding
universe u
variable {M : Type u} [L.Structure M]

/-- A record contains the complete code of the strategy. Its winning side
is unique for a given row, even among different records. -/
def winningCode (A r w : M) : Prop :=
  binary r ∧ ∃ s, strategyCode s w ∧ (winsI A r s ∨ winsII A r s)

def recordPair (A p : M) : Prop :=
  ∃ r w, orderedPair p r w ∧ winningCode A r w

def rowRecords (A R : M) : Prop :=
  ∀ p, mem p R ↔ recordPair A p

def lookupDomain (A c r : M) : Prop :=
  ∃ j w, interleave j c r ∧ winningCode A r w ∧ turingLe w j

def lookupSet (A c E : M) : Prop :=
  ∀ r, mem r E ↔ binary r ∧ lookupDomain A c r

end IU822Internal


namespace IU822Internal.Code
universe u
variable {α : Type} {M : Type u} [L.Structure M]
open StrategyCoding

theorem dwinningCode (A r w : α) :
    Expressible (M := M) (fun valuation => winningCode (valuation A) (valuation r) (valuation w)) :=
  dand (dbinary r) (dex (dand (dstrategyCode (.inr ()) (.inl w)) (dor (dwinsI (.inl A) (.inl r) (.inr ())) (dwinsII (.inl A) (.inl r) (.inr ())))))

theorem drecordPair (A p : α) :
    Expressible (M := M) (fun valuation => recordPair (valuation A) (valuation p)) :=
  dex (dex (dand (dorderedPair (.inl (.inl p)) (.inl (.inr ())) (.inr ())) (dwinningCode (.inl (.inl A)) (.inl (.inr ())) (.inr ()))))

theorem drowRecords (A R : α) :
    Expressible (M := M) (fun valuation => rowRecords (valuation A) (valuation R)) :=
  dall (diff (dmem (.inr ()) (.inl R)) (drecordPair (.inl A) (.inr ())))

theorem dlookupDomain (A c r : α) :
    Expressible (M := M) (fun valuation => lookupDomain (valuation A) (valuation c) (valuation r)) :=
  dex (dex (dand (dinterleave (.inl (.inr ())) (.inl (.inl c)) (.inl (.inl r))) (dand (dwinningCode (.inl (.inl A)) (.inl (.inl r)) (.inr ())) (dturingLe (.inr ()) (.inl (.inr ()))))))

theorem dlookupSet (A c E : α) :
    Expressible (M := M) (fun valuation => lookupSet (valuation A) (valuation c) (valuation E)) :=
  dall (diff (dmem (.inr ()) (.inl E)) (dand (dbinary (.inr ())) (dlookupDomain (.inl A) (.inl c) (.inr ()))))

end IU822Internal.Code

namespace IU822Internal
open StrategyCoding Code FirstOrder FirstOrder.Language
universe u
variable {M : Type u} [L.Structure M]

theorem winningCode.binary_code {A r w : M} (hw : winningCode A r w) : binary w := by
  obtain ⟨_,_,hc,_⟩ := hw
  exact hc.2.1

theorem ad_winningCode (h : M ⊨ zf) (had : internalAD M) (A : M)
    {r : M} (hr : binary r) : ∃ w, winningCode A r w := by
  obtain ⟨s,hs,hw⟩ := ad_sectionWinner h had A r
  obtain ⟨w,hc,_⟩ := zf_strategyCode h hs
  exact ⟨w,hr,s,hc,hw⟩

theorem zf_rowRecords (h : M ⊨ zf) (A : M) : ∃! R, rowRecords A R := by
  obtain ⟨B,hB⟩ := zf_binaryCarrier h
  obtain ⟨D,hD⟩ := zf_productBound h B B
  have hd : (Set.univ : Set M).Definable₁ L {p | recordPair A p} :=
    parameters (M := M) (n := 1) (k := 1)
      (drecordPair (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![A]
  obtain ⟨R,hR⟩ := zf_separation h D hd
  have hm : rowRecords A R := by
    intro p
    refine (hR p).trans ⟨And.right,fun hp => ⟨?_,hp⟩⟩
    obtain ⟨r,w,hop,hw⟩ := hp
    exact hD p r w ((hB r).mpr hw.1) ((hB w).mpr hw.binary_code) hop
  exact ⟨R,hm,fun S hS => zf_extensionality h S R fun p => (hS p).trans (hm p).symm⟩

theorem rowRecords.app_iff (h : M ⊨ zf) {A R : M} (hr : rowRecords A R) (r w : M) :
    app R r w ↔ winningCode A r w := by
  constructor
  · rintro ⟨p,hp,hm⟩
    obtain ⟨a,b,hq,hb⟩ := (hr p).mp hm
    obtain ⟨rfl,rfl⟩ := orderedPair_inj hp hq
    exact hb
  · intro hw
    obtain ⟨p,hp⟩ := zf_orderedPair h r w
    exact ⟨p,hp,(hr p).mpr ⟨r,w,hp,hw⟩⟩

theorem ad_internal_records (h : M ⊨ zf) (had : internalAD M) (A : M) :
    ∃ R, rowRecords A R ∧
      (∀ r w, app R r w → binary r ∧ binary w) ∧
      ∀ r, binary r → ∃ w, app R r w := by
  obtain ⟨R,hR,_⟩ := zf_rowRecords h A
  refine ⟨R,hR,fun r w h' => ?_,fun r hr => ?_⟩
  · have hw := (hR.app_iff h r w).mp h'
    exact ⟨hw.1,hw.binary_code⟩
  · obtain ⟨w,hw⟩ := ad_winningCode h had A hr
    exact ⟨w,(hR.app_iff h r w).mpr hw⟩

theorem zf_lookupSet (h : M ⊨ zf) (A c : M) : ∃! E, lookupSet A c E := by
  obtain ⟨B,hB⟩ := zf_binaryCarrier h
  have hd : (Set.univ : Set M).Definable₁ L {r | lookupDomain A c r} :=
    parameters (M := M) (n := 2) (k := 1)
      (dlookupDomain (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![A,c]
  obtain ⟨E,hE⟩ := zf_separation h B hd
  have hm : lookupSet A c E := fun r => (hE r).trans (and_congr (hB r) Iff.rfl)
  exact ⟨E,hm,fun J hJ => zf_extensionality h J E fun r => (hJ r).trans (hm r).symm⟩

theorem lookupDomain.at_degree (h : M ⊨ zf) {A c r d x : M} (hl : lookupDomain A c r)
    (hd : degreeOf d x) (ha : aboveJoin d c r) :
    ∃ w, winningCode A r w ∧ turingLe w x := by
  obtain ⟨j,w,hj,hw,hred⟩ := hl
  exact ⟨w,hw,hred.trans ((hd.above_iff j).mp ((hj.above_iff h d).mp ha))⟩

end IU822Internal
