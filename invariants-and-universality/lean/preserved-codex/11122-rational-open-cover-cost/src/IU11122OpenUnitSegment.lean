import IU11122PriceFormula

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j x b μ d S c F ν e t y u v w z p q r s l i n : V.obj}
variable {A B C U K L R H Q E G T X : V.obj}

/-- The support bounds of BinaryPushforward.unit on a signed cut. -/
def WithinUnit (V : ZFCModel.{0}) (y : V.obj) :=
  (∀ p, LessQ V p (plusQ 0 1) → V.mem p y) ∧
  (∀ p, V.mem p y → LessQ V p (plusQ 1 1))

def UnitSegment (V : ZFCModel.{0}) (S U : V.obj) :=
  ∀ y, V.mem y U ↔ V.mem y S ∧ WithinUnit V y

theorem dWithinUnit (V : ZFCModel.{0}) (y : Nat) : V.D (fun z => WithinUnit V (z y)) := by
  have raw : V.D (fun z => ∃ a b, a = V.ordered V.empty (V.ordered V.empty V.one) ∧
      b = V.ordered V.empty (V.ordered V.one V.one) ∧
      (∀ p, LessQ V p a → V.mem p (z y)) ∧ (∀ p, V.mem p (z y) → LessQ V p b)) := by
    repeat' first | apply dLessQ | apply D.atom | apply D.some | apply D.both | apply D.every |
      apply D.imp | apply lifteq | apply tOrdered | apply tOne | apply tEmpty | apply tIndex
  apply raw.congr
  intro z
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩
    exact h
  exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem dUnitSegment (V : ZFCModel.{0}) (S U : Nat) :
    V.D (fun z => UnitSegment V (z S) (z U)) :=
  D.every ((D.atom V 0 (U+1)).iff ((D.atom V 0 (S+1)).both (dWithinUnit V 0)))

theorem make_unit_segment (P : BinaryPushforward V j x b μ d S c F ν) :
    ∃ U, UnitSegment V S U ∧ Pre V.toSets x F U x := by
  obtain ⟨U,hU⟩ := V.cut S (V.env V.empty) (fun z => WithinUnit V (z 0)) (dWithinUnit V 0)
  exact ⟨U,hU,fun i => ⟨fun m => ⟨m,(hU _).mpr ⟨(P.measurable.1.2 _ m).1,P.unit _ m⟩⟩,And.left⟩⟩

def wideCode (V : ZFCModel.{0}) := openPair V (minusQ 1 1) (plusQ (1+1) 1)

theorem wide_mem (cat : OpenCatalog V K) : V.mem (wideCode V) K :=
  pair_mem_open cat (lessQ_iff.mpr
    ⟨sign_minus N.one_pos N.one_pos,sign_plus _ N.one_pos,lt_mp _ _ _ _⟩)

theorem within_wide (h : WithinUnit V y) :
    OpenTest V (minusQ 1 1) (plusQ (1+1) 1) y := by
  have lower : LessQ V (minusQ 1 1) (plusQ 0 1) :=
    lessQ_iff.mpr ⟨sign_minus N.one_pos N.one_pos,sign_plus _ N.one_pos,lt_mp _ _ _ _⟩
  have upper : LessQ V (plusQ 1 1) (plusQ (1+1) 1) :=
    (lessQ_pp N.one_pos N.one_pos).mpr (times_lt (plus_incr _ N.one_pos) N.one_pos)
  exact ⟨h.1 _ lower,_,upper,fun m =>
    (lt_irrefl _ ((lessQ_pp N.one_pos N.one_pos).mp (h.2 _ m)))⟩

/-- The actual open interval (-1,2) has full binary preimage. -/
theorem wide_price (P : BinaryPushforward V j x b μ d S c F ν)
    (book : OpenBook V S c K H) (seg : UnitSegment V S U) :
    V.mem (V.app H (wideCode V)) c ∧ V.sub U (V.app H (wideCode V)) ∧
    Pre V.toSets x F (V.app H (wideCode V)) x ∧
    V.app ν (V.app H (wideCode V)) = V.app μ x ∧ UnitOne V.toSets (V.app μ x) := by
  have mark := wide_mem book.1
  have me := (book.2.1.2 _ mark).1
  have dec := decode_pair_iff.mp (book.2.2 _ mark)
  have cover : V.sub U (V.app H (wideCode V)) := by
    intro y m
    obtain ⟨my,within⟩ := (seg y).mp m
    exact (dec y).mpr ⟨my,within_wide within⟩
  have pre : Pre V.toSets x F (V.app H (wideCode V)) x := fun i =>
    ⟨fun m => ⟨m,cover _ ((seg _).mpr ⟨(P.measurable.1.2 _ m).1,P.unit i m⟩)⟩,And.left⟩
  have pr := P.product.2.2.2.1
  exact ⟨me,cover,pre,P.push _ _ me pr.1.2.1 pre,pr.2.2.2.2.1⟩

end
end IU11122
