import SiteGround

/-! A sufficient ground input independent of the prescribed closed set.
One relation lists untrimmed ranges at ordinals of countable cofinality.
Separation constructs the tails and their collection. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
universe u
namespace ClosedSites.Model
open ZFSet Set Order IUActualGroundForcing MixedBV.Ground
open scoped Classical
open MixedBV.Ground.Relative
variable {δ : Ordinal.{u}} {C : Set (Iic δ)} {M R : ZFSet.{u}}

/-- The relation may have arbitrary entries on other rows. -/
def Lists (δ : Ordinal.{u}) (R : ZFSet.{u}) :=
  ∀ i : Iic δ, i.val.cof = Cardinal.aleph0 →
    ∃ f : ℕ → Ordinal.{u}, StrictMono f ∧ (∀ n, f n < i.val) ∧
      (∀ t < i.val, ∃ n, t < f n) ∧
      ∀ y, pair (ord i.val) y ∈ R ↔ ∃ n, ord (f n) = y

def Tail (X R p y : ZFSet.{u}) : Prop :=
  pair p y ∈ R ∧ y ∈ p ∧ ∀ b ∈ X, b ∈ p → b ∈ y

theorem tail_isolated {p : Iic δ} {y : ZFSet.{u}}
    (h : Tail (closedSet C) R (ord p.val) y) : ¬ AccPt p (Filter.principal C) := by
  obtain ⟨b,hb,rfl⟩ := element h.2.1
  intro k
  obtain ⟨_,⟨j,hj,rfl⟩,lo,hi⟩ := (reaches_iff.mp (subspace.mp k)).2 b hb
  exact lo.not_ge (order_code.mp (h.2.2 _ ((set_decode C j).mpr hj) (order_code.mpr hi))).le

def strand {p : Iic δ} (F : Ladder C p) := ZFSet.range fun n => ord (F.atN n)

theorem trim (hc : Admissible C) (r : Lists δ R) (p : Tip C) :
    ∃ L : Ladder C p.val, ∀ y, y ∈ strand L ↔ Tail (closedSet C) R (ord p.val.val) y := by
  obtain ⟨f,inc,lt,reach,eq⟩ := r p.val (hc.2 _ p.property.1 p.property.2)
  have existsStart : ∃ n, ∀ z ∈ C, z < p.val → z.val < f n := by
    obtain ⟨x,hx,upper⟩ := gap (mt subspace.mpr p.property.2) (hc.limit p.property.1).pos
    obtain ⟨n,hn⟩ := reach x hx
    exact ⟨n,fun z hz h => (upper _ ⟨z,hz,rfl⟩ h).trans_lt hn⟩
  let k := Nat.find existsStart
  let L : Ladder C p.val :=
    ⟨fun n => f (k+n),fun _ _ e => inc (Nat.add_lt_add_left e _),fun _ => lt _,
      fun z hz h n => (Nat.find_spec existsStart z hz h).trans_le
        (inc.monotone (Nat.le_add_right k n)),by
      intro t ht
      obtain ⟨m,hm⟩ := reach t ht
      exact ⟨m,hm.trans_le (inc.monotone (Nat.le_add_left _ _))⟩⟩
  refine ⟨L,fun y => ?_⟩
  rw [strand,ZFSet.mem_range,Tail,eq]
  constructor
  · rintro ⟨n,rfl⟩
    refine ⟨⟨k+n,rfl⟩,order_code.mpr (L.lt _),?_⟩
    intro b hb bp
    obtain ⟨z,rfl⟩ := ZFSet.mem_range.mp hb
    exact order_code.mpr (L.past _ z.property (order_code.mp bp) n)
  · rintro ⟨⟨n,rfl⟩,_,h⟩
    have le : k ≤ n := Nat.find_min' existsStart fun z hz hz' =>
      order_code.mp (h _ ((set_decode C z).mpr hz) (order_code.mpr hz'))
    exact ⟨n-k,congrArg (fun a => ord (f a)) (Nat.add_sub_of_le le)⟩

theorem from_ranges (U : Space M) (hd : ord δ ∈ M) (hr : R ∈ M)
    (r : Lists δ R) : LadderChoice M δ := by
  intro C hC hc
  choose F hf using trim hc r
  have small (p : Tip C) : strand (F p) ⊆ ord δ := by
    intro y hy
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hy
    exact order_code.mpr (((F p).lt n).trans_le p.val.property)
  obtain ⟨P,hP,pow⟩ := U.power hd
  have each (p : Tip C) : strand (F p) ∈ P := by
    have hp := U.down hC ((set_decode C p.val).mpr p.property.1)
    have v := (two hC hr).cons hp
    have x := parameter v 0
    obtain ⟨Y,hY,e⟩ := select U hd v ((Test.edge U x input (parameter v 2)).and
      ((Test.mem input x).and (Test.every U (parameter v 1)
        ((Test.mem Slot.new x.up).imp (Test.mem Slot.new input.up)))))
    have eq : strand (F p) = Y := by
      ext y
      rw [e]
      exact ⟨fun h => ⟨small p h,(hf p y).mp h⟩,fun h => (hf p y).mpr h.2⟩
    exact (pow _).mpr ⟨eq.symm ▸ hY,small p⟩
  have v := (two hC hr).cons hd
  have c := parameter v 1
  obtain ⟨Y,hY,e⟩ := select U hP v ((Test.Nonvoid U input).and
    (Test.someIn U c (Test.every U (parameter v 0).up
      ((Test.mem Slot.new input.up.up).iff
        ((Test.edge U Slot.new.up Slot.new (parameter v 2).up.up).and
          ((Test.mem Slot.new Slot.new.up).and (Test.every U c.up.up
            ((Test.mem Slot.new Slot.new.up.up).imp (Test.mem Slot.new Slot.new.up)))))))))
  refine ⟨F,?_⟩
  have eq : bundle F = Y := by
    ext s
    rw [e,bundle,ZFSet.mem_range]
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨each p,⟨_,ZFSet.mem_range.mpr ⟨0,rfl⟩,rfl⟩,_,(set_decode C p.val).mpr p.property.1,
        fun z _ => hf p z⟩
    · rintro ⟨hs,⟨y,hy,_⟩,q,hq,h⟩
      obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp hq
      have sub := ((pow _).mp hs).2
      let p : Tip C := ⟨a.val,a.property,tail_isolated ((h _ (sub hy)).mp hy)⟩
      refine ⟨p,?_⟩
      change strand (F p) = s
      ext z
      exact ⟨fun k => (h _ (small p k)).mpr ((hf p z).mp k),
        fun k => (hf p z).mpr ((h _ (sub k)).mp k)⟩
  exact eq.symm ▸ hY

end ClosedSites.Model
end
