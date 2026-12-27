import PositiveBits1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative

variable {P R : InternalForcing M} {V f r : ZFSet.{u}} (U : Space M)
    (h : IsPair P V f r R) {G : Set R.Conditions}

def HasBits (M x b : ZFSet.{u}) :=
  ∃ p ∈ M, ∃ d ∈ M, x = pair p d ∧ ∃ e ∈ M, d = pair b e

def hasBitsTest {A : Type (u+1)} {e : Env M A} {x b : A → ZFSet.{u}}
    (hx : Slot e x) (hb : Slot e b) :
    Test e (fun w => HasBits M (x w) (b w)) :=
  Test.ex (Test.ex ((Test.pairIs U Slot.new.up Slot.new hx.up.up).and
    (Test.ex (Test.pairIs U hb.up.up.up Slot.new Slot.new.up))))

variable {p b i j c : ZFSet.{u}} {x : R.Conditions}

include U in
theorem Entry.read (a : Entry P V f r x.val p b i j) : HasBits M x.val b := by
  have v := U.pairing (fin_mem.mp a.pos).2.1 (fin_mem.mp a.neg).2.1
  exact ⟨_,U.down P.carrier_mem a.base,_,U.pairing (fin_mem.mp a.bits).2.1 v,a.code,_,v,rfl⟩

theorem Entry.unique (a : Entry P V f r x.val p b i j) (k : HasBits M x.val c) : b = c := by
  obtain ⟨_,_,_,_,m,_,_,d⟩ := k
  exact (pair_inj.mp (((pair_inj.mp (a.code.symm.trans m)).2).trans d)).1

include U in
theorem bit_meet (g : Generic R G) {D : ZFSet.{u}} (hd : D ∈ M)
    (dense : ∀ x : R.Conditions, ∃ y : R.Conditions, R.le y x ∧ ∃ b ∈ D, HasBits M y.val b) :
    ∃ x ∈ G, ∃ b ∈ D, HasBits M x.val b := by
  have v := two hd hd
  obtain ⟨F,hF,he⟩ := select U R.carrier_mem v
    (Test.someIn U (parameter v 0) (hasBitsTest U input.up Slot.new))
  obtain ⟨p,hp,k⟩ := g.meets hF (fun _ hu => ((he _).mp hu).1) (by
    intro x
    obtain ⟨y,l,d⟩ := dense x
    exact ⟨y,l,(he _).mpr ⟨y.property,d⟩⟩)
  exact ⟨_,hp,((he _).mp k).2⟩

variable (hw : omega ∈ M) (hv : V ∈ M) (hb : digits.{u} ∈ M)

include U in
theorem bit_sets (hw : omega ∈ M) (hv : V ∈ M) (hb : digits.{u} ∈ M) : bitSets M V ∈ M :=
  fin_in U hw (U.prod (U.prod hv hw) hb)

include h U hw hv hb in
theorem pair_total (g : Generic R G) {t : ZFSet.{u}} (ht : t ∈ prod V omega) :
    ∃ x ∈ G, ∃ b, HasBits M x.val b ∧ ∃ d, pair t d ∈ b := by
  have v := two (U.down (U.prod hv hw) ht) hb
  obtain ⟨D,hD,e⟩ := select U (bit_sets U hw hv hb) v
    (Test.someIn U (parameter v 1) (Test.edge U (parameter v 0).up Slot.new input.up))
  obtain ⟨x,hx,b,hb',k⟩ := bit_meet U g hD (by
    intro x
    obtain ⟨p,b,i,j,a⟩ := h.entry x
    by_cases l : ∃ d, pair t d ∈ b
    · obtain ⟨d,hd⟩ := l
      exact ⟨x,R.refl _,b,(e _).mpr ⟨a.bits,d,(pair_mem_prod.mp
        ((fin_mem.mp a.bits).1 hd)).2,hd⟩,a.read U⟩
    obtain ⟨y,le,s⟩ := IsPair.put U h hw hv hb a ht zero_digit (fun d hd => l ⟨d,hd⟩)
    exact ⟨y,le,_,(e _).mpr ⟨s.bits,_,zero_digit,mem_insert _ _⟩,s.read U⟩)
  obtain ⟨_,d,_,l⟩ := (e _).mp hb'
  exact ⟨x,hx,b,k,d,l⟩



theorem Entry.fresh (a : Entry P V f r x.val p b i j) (s t : ZFSet.{u}) :
    ∃ n ∈ omega, (∀ d, pair (pair s n) d ∉ b) ∧ (∀ d, pair (pair t n) d ∉ b) := by
  have avoid (u d : ZFSet.{u}) :
      Set.Finite ((fun n : ℕ => pair (pair u (number n)) d) ⁻¹' (b : Set ZFSet.{u})) :=
    Set.Finite.preimage (fun _ _ _ _ e => number_injective (pair_inj.mp (pair_inj.mp e).1).2)
      (finite_domain (fin_mem.mp a.bits).2.2)
  obtain ⟨n,_,hn⟩ := Set.infinite_univ.exists_notMem_finite
    (((avoid s ∅).union (avoid s one)).union ((avoid t ∅).union (avoid t one)))
  have off (u : ZFSet.{u}) (k : ¬(pair (pair u (number n)) ∅ ∈ b ∨ pair (pair u (number n)) one ∈ b))
      (d) (hd : pair (pair u (number n)) d ∈ b) : False := by
    have l : d ∈ digits := (pair_mem_prod.mp ((fin_mem.mp a.bits).1 hd)).2
    rcases mem_pair.mp l with rfl|rfl
    · exact k (.inl hd)
    exact k (.inr hd)
  exact ⟨_,number_mem n,off s (fun k => hn (.inl k)),off t (fun k => hn (.inr k))⟩

include h U hw hv hb in
theorem pair_split (g : Generic R G) {s t : ZFSet.{u}} (hs : s ∈ V) (ht : t ∈ V) (ne : s ≠ t) :
    ∃ x ∈ G, ∃ b, HasBits M x.val b ∧ Different s t b := by
  have v := (((two (U.down hb one_digit) hw).cons (U.down hb zero_digit)).cons
    (U.down hv ht)).cons (U.down hv hs)
  obtain ⟨D,hD,e⟩ := select U (bit_sets U hw hv hb) v (different_test U
    (parameter v 0) (parameter v 1) input (parameter v 2) (parameter v 3) (parameter v 4))
  obtain ⟨x,hx,b,hb',k⟩ := bit_meet U g hD (by
    intro x
    obtain ⟨p,b,i,j,a⟩ := h.entry x
    obtain ⟨n,hn,u,w⟩ := a.fresh s t
    obtain ⟨y,l,a'⟩ := IsPair.put U h hw hv hb a (pair_mem_prod.mpr ⟨hs,hn⟩) zero_digit u
    obtain ⟨z,m,a''⟩ := IsPair.put U h hw hv hb a' (pair_mem_prod.mpr ⟨ht,hn⟩) one_digit
      (fun d hd => (mem_insert_iff.mp hd).elim
        (fun q => ne (pair_inj.mp (pair_inj.mp q).1).1.symm) (w d))
    exact ⟨z,R.trans (p := z) (q := y) (r := x) m l,_,(e _).mpr
      ⟨a''.bits,n,hn,mem_insert_of_mem _ (mem_insert _ _),mem_insert _ _⟩,a''.read U⟩)
  exact ⟨_,hx,_,k,((e _).mp hb').2⟩

include h in
theorem bit_mono {x y : R.Conditions} (l : R.le y x)
    (hx : HasBits M x.val b) (hy : HasBits M y.val c) : b ⊆ c := by
  obtain ⟨_,_,_,_,ex,_,_,dx⟩ := hx
  obtain ⟨_,_,_,_,ey,_,_,dy⟩ := hy
  obtain ⟨_,_,_,_,_,_,_,_,fy,fx,_,_,_,_,_,_,_,_,_,sy,sx,k,_⟩ := (h.order _ _).mp l
  rw [← (pair_inj.mp (sx.symm.trans (((pair_inj.mp (fx.symm.trans ex)).2).trans dx))).1,
    ← (pair_inj.mp (sy.symm.trans (((pair_inj.mp (fy.symm.trans ey)).2).trans dy))).1]
  exact k


end IU1634.Internal
