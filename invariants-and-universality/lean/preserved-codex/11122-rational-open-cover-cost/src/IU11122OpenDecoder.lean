import IU11122OpenCatalog

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j x b μ d S c F ν e t y u v w z p q r s l i n : V.obj}
variable {A B C U K L R H Q E G T X : V.obj}

def OpenDecode (V : ZFCModel.{0}) (S i e : V.obj) :=
  ∀ y, V.mem y e ↔ V.mem y S ∧ ∃ l r, i = openPair V l r ∧ OpenTest V l r y

theorem dOpenDecode (V : ZFCModel.{0}) (S i e : Nat) :
    V.D (fun z => OpenDecode V (z S) (z i) (z e)) := by
  unfold OpenDecode openPair
  repeat' first | apply dOpenTest | apply D.every | apply D.iff | apply D.atom | apply D.both |
    apply D.some | apply lifteq | apply tOrdered | apply tOne | apply tIndex

theorem decode_pad_iff : OpenDecode V S (openPad V) e ↔ e = V.empty := by
  have no (l r) : openPad V ≠ openPair V l r :=
    fun eq => tag_neq V (ordered_inj (M := V) eq).1
  constructor
  · intro h
    apply V.laws.ext
    intro y
    exact iff_of_false (fun m => by
      obtain ⟨l,r,k,_⟩ := ((h y).mp m).2
      exact no l r k) (V.laws.empty_spec y)
  rintro rfl y
  exact iff_of_false (V.laws.empty_spec y) (by rintro ⟨_,l,r,k,_⟩; exact no l r k)

theorem decode_pair_iff : OpenDecode V S (openPair V l r) e ↔
    ∀ y, V.mem y e ↔ V.mem y S ∧ V.mem l y ∧ ∃ s, LessQ V s r ∧ ¬ V.mem s y := by
  refine forall_congr' fun y => iff_congr Iff.rfl (and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨a,b,h,t⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (ordered_inj (M := V) h).2
    exact t
  exact fun t => ⟨l,r,rfl,t⟩

theorem open_decode_unique (h : OpenDecode V S i e) (k : OpenDecode V S i t) : e = t :=
  V.laws.ext _ _ fun y => (h y).trans (k y).symm

theorem decode_event (rc : Rays V S c) (hi : OpenMark V i) :
    ∃! e, V.mem e c ∧ OpenDecode V S i e := by
  rcases hi with rfl|⟨l,r,rfl,_⟩
  · have em : V.mem V.empty c := rc.1.2.2.1 _ _ _ rc.1.2.1 rc.1.2.1 (fun y =>
      iff_of_false (V.laws.empty_spec y) (fun h => h.2 h.1))
    exact ⟨_,⟨em,decode_pad_iff.mpr rfl⟩,fun _ h => decode_pad_iff.mp h.2⟩
  obtain ⟨e,⟨m,h⟩,_⟩ := open_event_unique rc l r
  have dec : OpenDecode V S (openPair V l r) e := decode_pair_iff.mpr h
  exact ⟨e,⟨m,dec⟩,fun _ g => open_decode_unique g.2 dec⟩

def OpenBook (V : ZFCModel.{0}) (S c K H : V.obj) :=
  OpenCatalog V K ∧ V.Map H K c ∧ ∀ i, V.mem i K → OpenDecode V S i (V.app H i)

theorem open_book (rc : Rays V S c) : ∃ K H, OpenBook V S c K H := by
  obtain ⟨K,cat⟩ := open_catalog V
  obtain ⟨R,h⟩ := V.relate K c (V.env S)
    (fun z => OpenDecode V (z 2) (z 0) (z 1)) (dOpenDecode V 5 0 1)
  obtain ⟨H,m,read⟩ := select h (fun i mi => (decode_event rc ((cat i).mp mi)).exists)
  exact ⟨K,H,cat,m,read⟩

theorem dOpenBook (V : ZFCModel.{0}) (S c K H : Nat) :
    V.D (fun z => OpenBook V (z S) (z c) (z K) (z H)) := by
  have raw : V.D (fun z => OpenCatalog V (z K) ∧ V.Map (z H) (z K) (z c) ∧
      ∀ i, V.mem i (z K) → ∃ e, V.atPair (z H) i e ∧ OpenDecode V (z S) i e) := by
    repeat' first | apply dOpenCatalog | apply D.graph | apply dOpenDecode | apply D.atPair |
      apply D.every | apply D.some | apply D.both | apply D.imp | apply D.atom
  apply raw.congr
  intro z
  constructor
  · rintro ⟨k,m,sel⟩
    refine ⟨k,m,fun i mi => ?_⟩
    obtain ⟨e,he,de⟩ := sel i mi
    rw [map_at m he]
    exact de
  exact fun h => ⟨h.1,h.2.1,fun i mi => ⟨_,(h.2.1.2 _ mi).2,h.2.2 i mi⟩⟩

def EventList (V : ZFCModel.{0}) (K H c p E : V.obj) :=
  V.Map p V.omega K ∧ V.Map E V.omega c ∧
    ∀ n, V.mem n V.omega → V.app E n = V.app H (V.app p n)

theorem list_decoded (book : OpenBook V S c K H) (ls : EventList V K H c p E)
    (mn : V.mem n V.omega) : OpenDecode V S (V.app p n) (V.app E n) := by
  rw [ls.2.2 n mn]
  exact book.2.2 _ (ls.1.2 n mn).1

theorem make_event_list (book : OpenBook V S c K H) (mp : V.Map p V.omega K) :
    ∃ E, EventList V K H c p E ∧ ∀ n, V.mem n V.omega →
      OpenDecode V S (V.app p n) (V.app E n) := by
  obtain ⟨E,m,h⟩ := compose_internal mp book.2.1
  have ls : EventList V K H c p E := ⟨mp,m,h⟩
  exact ⟨E,ls,fun _ mn => list_decoded book ls mn⟩

end
end IU11122
