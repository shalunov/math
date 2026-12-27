import StemDictionary
/-! An omega-by-omega grid in a single real. The zero column signals
presence and successor columns give all bits of the dictionary entry. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.StemCode
variable {V : ZFCModel.{0}}

variable {Q π f R r i k j b : V.obj}

def Address (V : ZFCModel.{0}) (π i k b : V.obj) :=
  ∃ t, t = V.ordered i k ∧ V.atPair π t b

theorem address_iff : Address V π i k b ↔ V.atPair π (V.ordered i k) b := by
  constructor
  · rintro ⟨t,rfl,h⟩
    exact h
  · exact fun h => ⟨_,rfl,h⟩

theorem Grid.total (p : Grid V π) (a : V.mem i V.omega) (d : V.mem k V.omega) :
    ∃ b, V.mem b V.omega ∧ Address V π i k b := by
  obtain ⟨_,t,m,_⟩ := p
  obtain ⟨h,l⟩ := m.2 _ ((product_entry t _ _).mpr ⟨a,d⟩)
  exact ⟨_,h,address_iff.mpr l⟩

theorem Grid.unique (p : Grid V π) {x y : V.obj}
    (a : Address V π i k b) (d : Address V π x y b) : i = x ∧ k = y := by
  obtain ⟨_,_,m,l⟩ := p
  have u := address_iff.mp a
  have v := address_iff.mp d
  exact ordered_inj (M := V) (l _ _ (pair_domain m u).1 (pair_domain m v).1
    ((map_at m u).trans (map_at m v).symm))

def Bit (V : ZFCModel.{0}) (π r i k : V.obj) :=
  ∃ b, V.mem b r ∧ Address V π i k b

def Paint (V : ZFCModel.{0}) (zero f R i k : V.obj) :=
  ∃ q c, V.atPair R i q ∧ V.atPair f q c ∧
    (k = zero ∨ ∃ j, k = V.succ j ∧ V.mem j c)

def Written (V : ZFCModel.{0}) (π f R r : V.obj) :=
  ∀ i k, V.mem i V.omega → V.mem k V.omega →
    (Bit V π r i k ↔ Paint V V.empty f R i k)

theorem dPaint (V : ZFCModel.{0}) (z f r i k : Nat) :
    V.D (fun a => Paint V (a z) (a f) (a r) (a i) (a k)) := by
  unfold Paint
  repeat first | apply D.atPair | apply D.succEq | apply D.atom | apply D.equal | apply D.some | apply D.both | apply D.either

theorem write_real (p : Grid V π) (f R : V.obj) :
    ∃ r, V.mem r (C V) ∧ Written V π f R r := by
  obtain ⟨r,h⟩ := V.cut V.omega (push π (push V.empty (push f (V.env R))))
    (fun s => ∃ i k, Address V (s 1) i k (s 0) ∧ Paint V (s 2) (s 3) (s 4) i k)
    (by unfold Address
        repeat first | apply dPaint | apply D.orderedEq | apply D.atPair | apply D.both | apply D.some)
  change ∀ b, V.mem b r ↔ V.mem b V.omega ∧
    ∃ i k, Address V π i k b ∧ Paint V V.empty f R i k at h
  refine ⟨r,(V.laws.power_spec _ _).mpr (fun _ a => ((h _).mp a).1),?_⟩
  intro i k hi hk
  constructor
  · rintro ⟨b,hb,a⟩
    obtain ⟨_,x,y,d,e⟩ := (h _).mp hb
    obtain ⟨rfl,rfl⟩ := p.unique a d
    exact e
  · intro e
    obtain ⟨b,hb,a⟩ := p.total hi hk
    exact ⟨_,(h _).mpr ⟨hb,_,_,a,e⟩,a⟩

def Read (V : ZFCModel.{0}) (o zero C₀ π f r i q : V.obj) :=
  Bit V π r i zero ∧ ∃ c, V.mem c C₀ ∧ V.atPair f q c ∧
    ∀ j, V.mem j o → ((∃ k, k = V.succ j ∧ Bit V π r i k) ↔ V.mem j c)

theorem dRead (V : ZFCModel.{0}) (o z c p f r i q : Nat) :
    V.D (fun a => Read V (a o) (a z) (a c) (a p) (a f) (a r) (a i) (a q)) := by
  unfold Read Bit Address
  repeat first | apply D.orderedEq | apply D.succEq | apply D.atPair | apply D.atom | apply D.imp | apply D.both | apply D.some | apply D.every | apply D.iff

theorem read_iff (q : V.obj) :
    Read V V.omega V.empty (C V) π f r i q ↔
    Bit V π r i V.empty ∧ ∃ c, V.mem c (C V) ∧ V.atPair f q c ∧
      ∀ j, V.mem j V.omega → (Bit V π r i (V.succ j) ↔ V.mem j c) := by
  simp only [Read, exists_eq_left]

end IU13B2.Dyadic.StemCode
