import IU11122RationalPushforward

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j x b μ d S c F ν e t y u v w z p q r s l i n : V.obj}
variable {A B C U K L R H Q E G T X : V.obj}

/-- Tag zero has a single payload. Tag one carries two raw signed codes. -/
def openPad (V : ZFCModel.{0}) := V.ordered V.empty V.empty

def openPair (V : ZFCModel.{0}) (l r : V.obj) :=
  V.ordered V.one (V.ordered l r)

def OpenMark (V : ZFCModel.{0}) (i : V.obj) :=
  i = openPad V ∨ ∃ l r, i = openPair V l r ∧ LessQ V l r

def OpenCatalog (V : ZFCModel.{0}) (K : V.obj) :=
  ∀ i, V.mem i K ↔ OpenMark V i

theorem dOpenMark (V : ZFCModel.{0}) (i : Nat) :
    V.D (fun z => OpenMark V (z i)) := by
  unfold OpenMark openPad openPair
  repeat' first | apply dLessQ | apply D.either | apply D.both | apply D.some |
    apply lifteq | apply tOrdered | apply tEmpty | apply tOne | apply tIndex

theorem dOpenCatalog (V : ZFCModel.{0}) (K : Nat) :
    V.D (fun z => OpenCatalog V (z K)) :=
  D.every ((D.atom V 0 (K+1)).iff (dOpenMark V 0))

theorem open_catalog (V : ZFCModel.{0}) : ∃ K, OpenCatalog V K := by
  obtain ⟨Q,hq⟩ := signed_pool V
  obtain ⟨T,ht⟩ := V.cartesian Q Q
  obtain ⟨U,hu⟩ := V.cartesian V.two (V.adjoin T V.empty)
  obtain ⟨K,hk⟩ := V.cut U (V.env V.empty) (fun z => OpenMark V (z 0)) (dOpenMark V 0)
  refine ⟨K,fun i => (hk i).trans (and_iff_right_of_imp ?_)⟩
  rintro (rfl|⟨l,r,rfl,h⟩)
  · exact (hu _).mpr ⟨_,_,(two_iff V.laws _).mpr (.inl rfl),
      (V.adjoin_iff _ _ _).mpr (.inr rfl),rfl⟩
  obtain ⟨sl,sr,_⟩ := lessQ_iff.mp h
  exact (hu _).mpr ⟨_,_,(two_iff V.laws _).mpr (.inr rfl),
    (V.adjoin_iff _ _ _).mpr (.inl ((ht _).mpr ⟨l,r,(hq l).mpr sl,(hq r).mpr sr,rfl⟩)),rfl⟩

theorem pad_mem (cat : OpenCatalog V K) : V.mem (openPad V) K :=
  (cat _).mpr (.inl rfl)

theorem pair_mem_open (cat : OpenCatalog V K) (lt : LessQ V l r) :
    V.mem (openPair V l r) K := (cat _).mpr (.inr ⟨_,_,rfl,lt⟩)

/-- A strict upper bound needs a smaller signed rational outside y. -/
def OpenTest (V : ZFCModel.{0}) (l r y : V.obj) :=
  V.mem l y ∧ ∃ s, LessQ V s r ∧ ¬ V.mem s y

theorem dOpenTest (V : ZFCModel.{0}) (l r y : Nat) :
    V.D (fun z => OpenTest V (z l) (z r) (z y)) :=
  (D.atom V l y).both (D.some ((dLessQ V 0 (r+1)).both (D.neg (D.atom V 0 (y+1)))))

theorem signed_enumeration (V : ZFCModel.{0}) :
    ∃ Q, (∀ q, V.mem q Q ↔ SignedQ V q) ∧ Enumerated V Q := by
  obtain ⟨Q,hq⟩ := signed_pool V
  obtain ⟨J,jp⟩ := V.cartesian V.omega V.omega
  exact ⟨Q,hq,onto_of_small (signed_count jp hq) ⟨_,(hq _).mpr (sign_plus 0 N.one_pos)⟩⟩

theorem observed_open (rc : Rays V S c) (l r : V.obj) :
    Observed V S c (OpenTest V l r) := by
  obtain ⟨Q,hq,en⟩ := signed_enumeration V
  let rel : GroundRelation V := fun z s y => LessQ V s (z 0) ∧ ¬ V.mem s y
  have dr : InternallyCodedRelation V rel := fun idx s y =>
    (dLessQ V s (idx 0)).both (D.neg (D.atom V s y))
  refine obs_and rc.1 (obs_ray rc l) (obs_congr (obs_some rc.1 en dr (V.env r)
    (fun s _ => obs_and rc.1 (obs_const rc.1 _) (obs_not rc.1 (obs_ray rc s)))) ?_)
  exact fun _ _ => exists_congr fun s =>
    and_iff_right_of_imp (fun h => (hq s).mpr (lessQ_iff.mp h.1).1)

theorem open_event_unique (rc : Rays V S c) (l r : V.obj) :
    ∃! e, V.mem e c ∧ ∀ y, V.mem y e ↔ V.mem y S ∧ OpenTest V l r y := by
  obtain ⟨e,me,he⟩ := realize_observed rc.1 (observed_open rc l r)
  exact ⟨e,⟨me,he⟩,fun t h => V.laws.ext _ _ fun y => (h.2 y).trans (he y).symm⟩

end
end IU11122
