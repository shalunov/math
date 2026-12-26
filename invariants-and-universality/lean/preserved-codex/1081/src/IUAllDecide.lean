import IUAllRelations
import IUActualGround

/-!
# Deciding single values of an enumeration

A single Separation instance collects positive atomic tests for the
name of the enumeration. Bounded Separation on this table decides
whether a different value can still occur at the given index. The
generic filter meets the decision set for each value and index. Thus
the table restricted to conditions excluding all rivals covers the
enumerated set, and remains single-valued under strengthening.
-/

set_option autoImplicit false
noncomputable section

namespace IU1081
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet IU1082 IU1082.Conventional
open RandomOrdinal.Formula (test)
open StreamOps (arg)

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:30 " ∨ₘ " => either
local infixr:25 " ⟹ₘ " => implies

namespace Decide

def testF (C O τ x i p : Tm) : Fm :=
  Eb C fun r => pack p r ∊ₘ O ∧ₘ E fun f => validGraph C f ∧ₘ
    E fun w => pack (pack x i) w ∊ₘ f ∧ₘ forcesMem C O r w τ

def tableSentence : Formula :=
  (A fun C => A fun O => A fun k => A fun w => A fun τ => A fun D =>
    separate D fun z => Eb k fun x => Eb w fun i => Eb C fun p =>
      z ≐ₘ pack x (pack i p) ∧ₘ testF C O τ x i p) 0

end Decide

def decideSentences : List Formula := [Decide.tableSentence]

theorem decideClosed (s : Formula) (hs : s ∈ decideSentences) : s.Scoped 0 := by
  obtain rfl := List.mem_singleton.mp hs
  decide

namespace Decide

def Entry (M C O k w τ z : Z) : Prop :=
  ∃ x ∈ k, ∃ i ∈ w, ∃ p ∈ C, z = pair x (pair i p) ∧ test M C O τ x i p

def Other (k T x i p : Z) : Prop :=
  ∃ y ∈ k, y ≠ x ∧ pair y (pair i p) ∈ T

def Clear (C O k T x i p : Z) : Prop :=
  ∀ q ∈ C, pair q p ∈ O → ¬ Other k T x i q

def otherF (k T x i p : Tm) : Fm :=
  Eb k fun y => negation (y ≐ₘ x) ∧ₘ pack y (pack i p) ∊ₘ T

def clearF (C O k T x i p : Tm) : Fm :=
  Ab C fun q => pack q p ∊ₘ O ⟹ₘ negation (otherF k T x i q)

def decF (C O k T x i p : Tm) : Fm :=
  otherF k T x i p ∨ₘ clearF C O k T x i p

def Accept (C O k w T z : Z) : Prop :=
  ∃ x ∈ k, ∃ i ∈ w, ∃ p ∈ C, z = pair x (pair i p) ∧ Clear C O k T x i p

def acceptF (C O k w T z : Tm) : Fm :=
  Eb k fun x => Eb w fun i => Eb C fun p =>
    z ≐ₘ pack x (pack i p) ∧ₘ clearF C O k T x i p

variable {M k τ T : Z} (P : InternalForcing M) (hM : ModelsGround M) (B : BoundedOps M)
    (h : ∀ s ∈ decideSentences, s.Realize M []) (hk : k ∈ M) (hτ : τ ∈ M)

def Table (k τ T : Z) : Prop :=
  ∀ x ∈ k, ∀ i ∈ ZFSet.omega, ∀ p ∈ P.carrier,
    pair x (pair i p) ∈ T ↔ test M P.carrier P.orderCode τ x i p

include hM B h hk hτ in
theorem table : ∃ T ∈ M, Table P k τ T := by
  have hs : tableSentence ∈ decideSentences := .head _
  have ev := (realize_iff P (hM.base P) _ (decideClosed _ hs)).mp (h _ hs)
  have bound := B.prod hk (B.prod B.infinity P.carrier_mem)
  have sep : DecisionFormula.Separate M (prod k (prod ZFSet.omega P.carrier))
      (Entry M P.carrier P.orderCode k ZFSet.omega τ) :=
    ev _ P.carrier_mem _ P.order_mem _ hk _ B.infinity _ hτ _ bound
  obtain ⟨T,hT,spec⟩ := sep
  refine ⟨T,hT,fun x hx i hi p hp => ?_⟩
  have he := pair_mem_prod.mpr ⟨hx,pair_mem_prod.mpr ⟨hi,hp⟩⟩
  rw [spec _ (P.down bound he),and_iff_right he]
  constructor
  · rintro ⟨y,_,j,_,q,_,eq,hy⟩
    obtain ⟨rfl,e⟩ := pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact hy
  · exact fun e => ⟨x,hx,i,hi,p,hp,rfl,e⟩

variable (hT : T ∈ M) (t : Table P k τ T) {G : Set P.Conditions} (hG : Generic P G)

include B hk hT in
theorem restrictTable :
    ∃ R ∈ M, ∀ x ∈ k, ∀ i ∈ ZFSet.omega, ∀ p ∈ P.carrier,
      pair x (pair i p) ∈ R ↔ pair x (pair i p) ∈ T ∧ Clear P.carrier P.orderCode k T x i p := by
  have hR := B.transfer (acceptF (arg 1) (arg 2) (arg 3) (arg 4) (arg 5) (arg 0) 0)
    (by decide) [P.carrier,P.orderCode,k,ZFSet.omega,T]
    (by simp [P.carrier_mem,P.order_mem,hk,B.infinity,hT]) hT
    (Accept P.carrier P.orderCode k ZFSet.omega T) (fun _ _ => Iff.rfl)
  refine ⟨_,hR,fun x hx i hi p hp => ?_⟩
  rw [mem_sep]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨y,_,j,_,q,_,eq,hy⟩
    obtain ⟨rfl,e⟩ := pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact hy
  · exact fun e => ⟨x,hx,i,hi,p,hp,rfl,e⟩

include t in
theorem strengthen {x i : Z} (hx : x ∈ k) (hi : i ∈ ZFSet.omega)
    {p q : P.Conditions} (hqp : P.le q p) (e : pair x (pair i p.val) ∈ T) :
    pair x (pair i q.val) ∈ T := by
  obtain ⟨r,hr,hpr,f⟩ := (t _ hx _ hi _ p.property).mp e
  exact (t _ hx _ hi _ q.property).mpr
    ⟨r,hr,P.trans (p := q) (q := p) (r := ⟨r,hr⟩) hqp hpr,f⟩

theorem clear_down {x i : Z} {p q : P.Conditions} (hqp : P.le q p)
    (e : Clear P.carrier P.orderCode k T x i p.val) :
    Clear P.carrier P.orderCode k T x i q.val :=
  fun r hr h' => e r hr (P.trans (p := ⟨r,hr⟩) (q := q) (r := p) h' hqp)

include t hG hM hτ hk B in
theorem truth {x i : Z} (hx : x ∈ k) (hi : i ∈ ZFSet.omega) :
    pair x i ∈ val P G τ ↔ ∃ p ∈ G, pair x (pair i p.val) ∈ T := by
  have hp := B.pair (P.down hk hx) (P.down B.infinity hi)
  have hc := checkName_mem P (hM.checkFragment P) hp
  have iff := ground_atomic_mem P hM hG hc hτ
  rw [val_check P hG] at iff
  rw [iff]
  constructor
  · rintro ⟨p,hg,hm⟩
    obtain ⟨F,hF,f⟩ := checkGraph P (hM.checkFragment P) hp
    exact ⟨p,hg,(t _ hx _ hi _ p.property).mpr
      ⟨_,p.property,P.refl p,F,hF,f.1,_,hc,CheckFormula.canonical P B.toGroundBase f,
        (DecisionFormula.member_iff P (hM.eqFragment P) p hc hτ).mpr hm⟩⟩
  · rintro ⟨p,hg,e⟩
    obtain ⟨r,hr,hpr,F,_,hf,w,hw,he,hm⟩ := (t _ hx _ hi _ p.property).mp e
    have hf' := (DecisionFormula.member_iff P (hM.eqFragment P) ⟨r,hr⟩ hw hτ).mp hm
    rw [CheckFormula.value_eq P B.toGroundBase hf he] at hf'
    exact ⟨⟨r,hr⟩,hG.upward hg hpr,hf'⟩

include hT hG hk B in
theorem meet {x i : Z} (hx : x ∈ k) (hi : i ∈ ZFSet.omega) :
    ∃ p ∈ G, Other k T x i p.val ∨ Clear P.carrier P.orderCode k T x i p.val := by
  have hD := B.transfer (decF (arg 1) (arg 2) (arg 3) (arg 4) (arg 5) (arg 6) (arg 0) 0)
    (by decide) [P.carrier,P.orderCode,k,T,x,i]
    (by simp [P.carrier_mem,P.order_mem,hk,hT,P.down hk hx,P.down B.infinity hi])
    P.carrier_mem (fun p => Other k T x i p ∨ Clear P.carrier P.orderCode k T x i p)
    (fun _ _ => Iff.rfl)
  obtain ⟨p,hp,hd⟩ := hG.meets hD sep_subset (by
    intro p
    by_cases u : ∃ q : P.Conditions, P.le q p ∧ Other k T x i q.val
    · obtain ⟨q,l,e⟩ := u
      exact ⟨q,l,mem_sep.mpr ⟨q.property,.inl e⟩⟩
    · exact ⟨p,P.refl p,mem_sep.mpr ⟨p.property,.inr
        (fun q hq l e => u ⟨⟨q,hq⟩,l,e⟩)⟩⟩)
  exact ⟨p,hp,(mem_sep.mp hd).2⟩

end Decide

open Decide

theorem decisions {M k : Z} (P : InternalForcing M) (hM : ModelsGround M) (B : BoundedOps M)
    (h : ∀ s ∈ decideSentences, s.Realize M []) (hk : k ∈ M) {G : Set P.Conditions}
    (hG : Generic P G) (hg : Counted (extension P G) k) :
    ∃ R ∈ M, (∀ x ∈ k, ∃ i ∈ ZFSet.omega, ∃ p ∈ P.carrier, pair x (pair i p) ∈ R) ∧
      (∀ x ∈ k, ∀ i ∈ ZFSet.omega, ∀ p ∈ P.carrier, ∀ q ∈ P.carrier,
        pair q p ∈ P.orderCode → pair x (pair i p) ∈ R → pair x (pair i q) ∈ R) ∧
      ∀ i ∈ ZFSet.omega, ∀ p ∈ P.carrier, ∀ x ∈ k, ∀ y ∈ k,
        pair x (pair i p) ∈ R → pair y (pair i p) ∈ R → x = y := by
  obtain ⟨g,hg',he⟩ := hg
  obtain ⟨⟨⟨τ,hτ⟩,_⟩,rfl⟩ := ZFSet.mem_range.mp hg'
  change Enumerates k (val P G τ) at he
  obtain ⟨T,hT,t⟩ := table P hM B h hk hτ
  obtain ⟨R,hR,r⟩ := restrictTable P B hk hT
  refine ⟨R,hR,?_,?_,?_⟩
  · intro x hx
    obtain ⟨n,hn⟩ := he.onto x hx
    have hi := nat_omega n
    obtain ⟨p,hp,e⟩ := (truth P hM B hk hτ t hG hx hi).mp hn
    obtain ⟨q,hq,d | c⟩ := meet P B hk hT hG hx hi
    · obtain ⟨y,hy,ne,ey⟩ := d
      have hny := (truth P hM B hk hτ t hG hy hi).mpr ⟨q,hq,ey⟩
      exact (ne (he.single hny hn)).elim
    · obtain ⟨s,_,sp,sq⟩ := hG.directed hp hq
      exact ⟨_,hi,_,s.property,(r _ hx _ hi _ s.property).mpr
        ⟨strengthen P t hx hi (p := p) (q := s) sp e,clear_down P (p := q) (q := s) sq c⟩⟩
  · intro x hx i hi p hp q hq l e
    obtain ⟨u,c⟩ := (r _ hx _ hi _ hp).mp e
    have le : P.le ⟨q,hq⟩ ⟨p,hp⟩ := l
    exact (r _ hx _ hi _ hq).mpr ⟨strengthen P t hx hi (p := ⟨p,hp⟩) (q := ⟨q,hq⟩) le u,
      clear_down P (p := ⟨p,hp⟩) (q := ⟨q,hq⟩) le c⟩
  · intro i hi p hp x hx y hy ex ey
    have c := ((r _ hx _ hi _ hp).mp ex).2
    have u := ((r _ hy _ hi _ hp).mp ey).1
    exact by_contra fun ne => c p hp (P.refl ⟨p,hp⟩) ⟨y,hy,Ne.symm ne,u⟩

end IU1081
