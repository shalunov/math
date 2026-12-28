import NativeFaceRanks1634

/-! The four faces cover every quadruple, allowing ties. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
open IU1634.Syntax.LMSW
noncomputable section
namespace Face
variable {V : ZFCModel.{0}} {K k m F H A B T U x y z w a b c d : V.obj}

def Short (V : ZFCModel.{0}) (H b c x : V.obj) :=
  Within V b c ∧ Within V b x ∧ Within V (rankAt V H b c) (rankAt V H b x)

def Anchor (V : ZFCModel.{0}) (F H a b c x : V.obj) :=
  Within V a b ∧ Within V a c ∧ Within V a x ∧
  (Short V H (rankAt V F a b) (rankAt V F a c) (rankAt V F a x) ∨
   Short V H (rankAt V F a c) (rankAt V F a b) (rankAt V F a x))

def Seat (V : ZFCModel.{0}) (F H a b c x : V.obj) :=
  Anchor V F H a b c x ∨ Anchor V F H b a c x ∨ Anchor V F H c a b x

theorem seatDP {Y : Type} {C : V.Ctx Y} {a b c x : Y → V.obj}
    (F H : V.obj) (i : DF C a) (j : DF C b) (l : DF C c) (t : DF C x) :
    DP C (fun y => Seat V F H (a y) (b y) (c y) (x y)) := by
  unfold Seat Anchor Short Within rankAt
  repeat first | apply DP.either | apply DP.both | apply DP.mem
               | assumption | apply DF.succ | apply DF.ev | apply DF.const

theorem short_cover (h : Ranks V V.omegaOne V.omegaTwo H)
    (u : V.mem x V.omegaTwo) (v : V.mem y V.omegaTwo) (t : V.mem z V.omegaTwo) :
    (Short V H y z x ∨ Short V H z y x) ∨
    (Short V H x z y ∨ Short V H z x y) ∨
    (Short V H x y z ∨ Short V H y x z) := by
  have top {a b c} (ha : V.mem a V.omegaTwo) (p : Within V a b) (q : Within V a c) :
      Short V H a b c ∨ Short V H a c b := by
    rcases larger (inf_one V).1.1 (h.mem ha p) (h.mem ha q) with l|l
    · exact .inl ⟨p,q,l⟩
    · exact .inr ⟨q,p,l⟩
  rcases max3 (inf_two V).1.1 u v t with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · rcases top u p q with l|l
    · exact .inr (.inr (.inl l))
    · exact .inr (.inl (.inl l))
  · rcases top v p q with l|l
    · exact .inr (.inr (.inr l))
    · exact .inl (.inl l)
  rcases top t p q with l|l
  · exact .inr (.inl (.inr l))
  · exact .inl (.inr l)

theorem seat_cover (n : V.Next V.omegaTwo K)
    (f : Ranks V V.omegaTwo K F) (h : Ranks V V.omegaOne V.omegaTwo H)
    (u : V.mem x K) (v : V.mem y K) (t : V.mem z K) (r : V.mem w K) :
    Seat V F H y z w x ∨ Seat V F H x z w y ∨ Seat V F H x y w z ∨ Seat V F H x y z w := by
  have top {a b c d} (ha : V.mem a K) (p : Within V a b) (q : Within V a c) (s : Within V a d) :
      Anchor V F H a c d b ∨ Anchor V F H a b d c ∨ Anchor V F H a b c d := by
    rcases short_cover h (f.mem ha p) (f.mem ha q) (f.mem ha s) with l|l|l
    · exact .inl ⟨q,s,p,l⟩
    · exact .inr (.inl ⟨p,s,q,l⟩)
    · exact .inr (.inr ⟨p,q,s,l⟩)
  rcases max4 n.1.1 u v t r with ⟨i,j,l⟩|⟨i,j,l⟩|⟨i,j,l⟩|⟨i,j,l⟩
  · rcases top u i j l with g|g|g
    · exact .inr (.inl (.inl g))
    · exact .inr (.inr (.inl (.inl g)))
    · exact .inr (.inr (.inr (.inl g)))
  · rcases top v i j l with g|g|g
    · exact .inl (.inl g)
    · exact .inr (.inr (.inl (.inr (.inl g))))
    · exact .inr (.inr (.inr (.inr (.inl g))))
  · rcases top t i j l with g|g|g
    · exact .inl (.inr (.inl g))
    · exact .inr (.inl (.inr (.inl g)))
    · exact .inr (.inr (.inr (.inr (.inr g))))
  rcases top r i j l with g|g|g
  · exact .inl (.inr (.inr g))
  · exact .inr (.inl (.inr (.inr g)))
  · exact .inr (.inr (.inl (.inr (.inr g))))

end Face
end
end IU1634.Native
