import IU222SharedWordArithmetic
import IU222CompactDyadicCut

/-! The same actual internally enumerated hit-word cardinalities survive a
common-omega transitive membership embedding. Consequently the compact
dyadic cut and every grid floor agree. This is not a Borel-law transfer. -/
open IU16410 IU823FO IU821FO IU222FO.DigitPredictor Classical
noncomputable section
namespace IU222FO.SharedNatGraph.Embed
universe u
variable {I O : Model.{u}} (e : Embed I O)
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8200

theorem card_forward {P : N I → Prop} {Q : N O → Prop} {n : N I}
    (c : Card P n) (t : ∀ i, Q (e.nat i) ↔ P i) : Card Q (e.nat n) := by
  obtain ⟨f,h⟩ := c
  refine ⟨e.inc f,?_,?_⟩
  · intro a b ha hb er
    obtain ⟨i,rfl⟩ := e.nat_onto a
    obtain ⟨j,rfl⟩ := e.nat_onto b
    rw [← e.nat_val,← e.nat_val] at er
    exact congrArg e.nat (h.1 i j ((e.nat_lt_iff _ _).mp ha) ((e.nat_lt_iff _ _).mp hb)
      (e.nat_injective er))
  · intro a
    obtain ⟨i,rfl⟩ := e.nat_onto a
    rw [t,h.2]
    constructor
    · rintro ⟨j,hj,k⟩
      exact ⟨e.nat j,(e.nat_lt_iff _ _).mpr hj,(e.nat_val f j).symm.trans (congrArg e.nat k)⟩
    · rintro ⟨b,hb,k⟩
      obtain ⟨j,rfl⟩ := e.nat_onto b
      exact ⟨j,(e.nat_lt_iff _ _).mp hb,e.nat_injective ((e.nat_val f j).trans k)⟩

theorem count_forward {P : N I → Prop} {Q : N O → Prop}
    (c : Card P (count P)) (t : ∀ i, Q (e.nat i) ↔ P i) : count Q = e.nat (count P) :=
  (e.card_forward c t).value

theorem nat_cyl (r : Real I) (n : N I) :
    e.nat (Cyl r n) = Cyl (e.real r) (e.nat n) := by
  unfold Cyl tab stack
  rw [e.nat_cp]
  have d : Step (fun i k => cp (bit r i) k) := fun i k => ((FnV.fixed (bitIn r)).call i).cp k
  have x := e.nat_iter 0 n
    (s:=fun i k => cp (bit r i) k) (t:=fun i k => cp (bit (e.real r) i) k) d
    (fun i k => by rw [e.nat_cp,e.real_bit])
  rw [e.nat_zero] at x
  rw [x]

private theorem unword_bit {M : Model.{u}} (w i : N M) :
    bit (unword w) i = IU823FO.bool (look w i) := by
  have h : Inside (fun u => look w u) :=
    graph_exists ((Num.const w).look (Num.norm (V.root M)))
  exact h.bit_tape i

theorem real_unword (w : N I) : e.real (unword w) = unword (e.nat w) := by
  apply Real.by_bit
  intro u
  obtain ⟨i,rfl⟩ := e.nat_onto u
  rw [← e.real_bit,unword_bit,unword_bit,e.nat_bool,e.nat_look]

private theorem level_iff_unword {M : Model.{u}} (n w : N M) :
    Level n w ↔ w = Cyl (unword w) n := by
  constructor
  · rintro ⟨x,rfl⟩
    exact cyl_eq (agreeCyl (unword_cyl (Cyl x n)))
  · exact fun h => ⟨unword w,h⟩

theorem level_iff (n w : N I) : Level (e.nat n) (e.nat w) ↔ Level n w := by
  rw [level_iff_unword,level_iff_unword,← e.real_unword,← e.nat_cyl]
  exact ⟨fun q => e.nat_injective q,congrArg e.nat⟩

private theorem slice_closed_hit {M : Model.{u}} (W : Real M) (j n w : N M) :
    slice (fun x => ¬OpenAt W j x) n w ↔ Level n w ∧ ClosedHit W j w := by
  constructor
  · rintro ⟨x,rfl,p⟩
    exact ⟨⟨x,rfl⟩,x,own _ _,p⟩
  · rintro ⟨⟨y,r⟩,x,l,p⟩
    have h : InCyl x (Cyl y n) := r ▸ l
    exact ⟨x,r.trans (cyl_eq (agreeCyl h)),p⟩

theorem compact_slice_iff (W : Real I) (j n w : N I) :
    slice (fun x => ¬OpenAt (e.real W) (e.nat j) x) (e.nat n) (e.nat w) ↔
      slice (fun x => ¬OpenAt W j x) n w := by
  rw [slice_closed_hit,slice_closed_hit,e.level_iff,e.closedHit_iff]

theorem compact_size_eq (W : Real I) (j n : N I) :
    size (fun x => ¬OpenAt (e.real W) (e.nat j) x) (e.nat n) =
      e.nat (size (fun x => ¬OpenAt W j x) n) := by
  exact e.count_forward (size_card (fun x => (openR W j x).neg) n) (e.compact_slice_iff W j n)

theorem nat_stretch (a k : N I) :
    e.nat (stretch a k) = stretch (e.nat a) (e.nat k) :=
  e.nat_iter a k dblStep (fun _ t => e.nat_plus t t)

theorem compact_strict_upper_iff (W : Real I) (j k b : N I) :
    StrictUpper (fun x => ¬OpenAt (e.real W) (e.nat j) x) (e.nat k) (e.nat b) ↔
      StrictUpper (fun x => ¬OpenAt W j x) k b := by
  apply (e.wordNumberLink W).exists_iff
  intro n
  change stretch (size (fun x => ¬OpenAt (e.real W) (e.nat j) x) (e.nat n)) (e.nat k) <
    stretch (e.nat b) (e.nat n) ↔ _
  rw [e.compact_size_eq,← e.nat_stretch,← e.nat_stretch,e.nat_lt_iff]

theorem compact_lower_iff (W : Real I) (j k b : N I) :
    GuaranteedLower (fun x => ¬OpenAt (e.real W) (e.nat j) x) (e.nat k) (e.nat b) ↔
      GuaranteedLower (fun x => ¬OpenAt W j x) k b := by
  apply (e.wordNumberLink W).all_iff
  intro n
  change stretch (e.nat b) (e.nat n) ≤
    stretch (size (fun x => ¬OpenAt (e.real W) (e.nat j) x) (e.nat n)) (e.nat k) ↔ _
  rw [e.compact_size_eq,← e.nat_stretch,← e.nat_stretch]
  exact (e.wordNumberLink W).le_iff _ _

theorem compact_floor_eq (W : Real I) (j k : N I) :
    floorAt (fun x => ¬OpenAt (e.real W) (e.nat j) x) (e.nat k) =
      e.nat (floorAt (fun x => ¬OpenAt W j x) k) := by
  let P := fun x => ¬OpenAt W j x
  let Q := fun x => ¬OpenAt (e.real W) (e.nat j) x
  let b := floorAt P k
  have m : FloorBracket P k b := floor_spec (fun x => (openR W j x).neg) k
  have n : FloorBracket Q (e.nat k) (e.nat b) := by
    refine ⟨(e.compact_lower_iff W j k b).mpr m.1,?_⟩
    rw [← e.nat_succ,e.compact_lower_iff]
    exact m.2
  exact floor_unique (floor_spec (fun x => (openR (e.real W) (e.nat j) x).neg) (e.nat k)) n

end IU222FO.SharedNatGraph.Embed
