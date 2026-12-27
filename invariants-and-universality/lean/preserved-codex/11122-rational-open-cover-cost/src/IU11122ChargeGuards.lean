import IU11122PrefixCharges

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j x b μ d S c F ν e t y u v w z p q r s l i n : V.obj}
variable {A B C U K L R H Q E G T X : V.obj}

/-- All applications in this guarded presentation have graph witnesses. -/
def RawCharges (V : ZFCModel.{0}) (ν E s : V.obj) :=
  (∃ T, V.Map s V.omega T) ∧ V.atPair s V.empty V.empty ∧
  ∀ n, V.mem n V.omega → ∃ a e u v, V.atPair s n a ∧ V.atPair E n e ∧
    V.atPair ν e u ∧ V.atPair s (V.succ n) v ∧ Cut V.toSets a ∧ Add V.toSets a u v

theorem dRawCharges (V : ZFCModel.{0}) (ν E s : Nat) :
    V.D (fun z => RawCharges V (z ν) (z E) (z s)) := by
  unfold RawCharges
  repeat' first | apply liftgraph | apply liftatPair | apply dCut | apply dAdd | apply D.some |
    apply D.every | apply D.imp | apply D.both | apply liftatom |
    apply tSucc | apply tIndex | apply tOmega | apply tEmpty

theorem rawCharges_iff (pr : Probability V.toSets S c ν) (mE : V.Map E V.omega c) :
    RawCharges V ν E s ↔ Totals V ν E s := by
  obtain ⟨_,mν⟩ := pr.2.1
  constructor
  · rintro ⟨⟨T,ms⟩,start,step⟩
    refine ⟨⟨T,ms⟩,map_at ms start,?_⟩
    intro n mn
    obtain ⟨a,e,u,v,sa,ee,nu,sv,ca,ad⟩ := step n mn
    rw [map_at ms sa,map_at mE ee,map_at mν nu,map_at ms sv]
    exact ⟨ca,ad⟩
  rintro ⟨⟨T,ms⟩,start,step⟩
  have init := (ms.2 _ V.laws.infinity.1.1).2
  rw [start] at init
  refine ⟨⟨T,ms⟩,init,fun n mn => ?_⟩
  have e := mE.2 _ mn
  exact ⟨_,_,_,_,(ms.2 _ mn).2,e.2,(mν.2 _ e.1).2,
    (ms.2 _ (V.laws.infinity.1.2 _ mn)).2,step _ mn⟩

def RawEventList (V : ZFCModel.{0}) (K H c p E : V.obj) :=
  V.Map p V.omega K ∧ V.Map E V.omega c ∧
  ∀ n, V.mem n V.omega → ∃ i e, V.atPair p n i ∧ V.atPair H i e ∧ V.atPair E n e

theorem dRawEventList (V : ZFCModel.{0}) (K H c p E : Nat) :
    V.D (fun z => RawEventList V (z K) (z H) (z c) (z p) (z E)) := by
  unfold RawEventList
  repeat' first | apply liftgraph | apply D.atPair | apply D.some | apply D.every | apply D.imp | apply D.both |
    apply liftatom | apply tIndex | apply tOmega

theorem rawEventList_iff (book : OpenBook V S c K H) :
    RawEventList V K H c p E ↔ EventList V K H c p E := by
  constructor
  · rintro ⟨mp,mE,h⟩
    refine ⟨mp,mE,fun n mn => ?_⟩
    obtain ⟨i,e,pi,ie,ne⟩ := h n mn
    rw [map_at mE ne,map_at mp pi,map_at book.2.1 ie]
  rintro ⟨mp,mE,h⟩
  refine ⟨mp,mE,fun n mn => ?_⟩
  have ne := (mE.2 n mn).2
  rw [h n mn] at ne
  exact ⟨_,_,(mp.2 n mn).2,(book.2.1.2 _ (mp.2 n mn).1).2,ne⟩

def OpenCover (V : ZFCModel.{0}) (K H c A p E : V.obj) :=
  EventList V K H c p E ∧ ∀ y, V.mem y A → ∃ n, V.mem n V.omega ∧ V.mem y (V.app E n)

def RawOpenCover (V : ZFCModel.{0}) (K H c A p E : V.obj) :=
  RawEventList V K H c p E ∧ Hits V A E

theorem dRawOpenCover (V : ZFCModel.{0}) (K H c A p E : Nat) :
    V.D (fun z => RawOpenCover V (z K) (z H) (z c) (z A) (z p) (z E)) := by
  unfold RawOpenCover Hits
  repeat' first | apply dRawEventList | apply D.atPair | apply D.atom | apply D.some |
    apply D.every | apply D.imp | apply D.both | apply liftatom | apply tIndex | apply tOmega

theorem rawOpenCover_iff (book : OpenBook V S c K H) :
    RawOpenCover V K H c A p E ↔ OpenCover V K H c A p E := by
  unfold RawOpenCover OpenCover
  rw [rawEventList_iff book]
  exact and_congr_right fun h => hits_iff (V := V) h.2.1

end
end IU11122
