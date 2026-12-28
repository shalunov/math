import IU13BCandidatePack

namespace IU13B.ModelBT.Wadge.Projective.Candidate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1500000

open Columns

def Arguments (M : ZFCModel.{0}) (h g u v r x y n : M.obj) :=
  (M.mem n x ↔ Bit M h g r u n) ∧ (M.mem n y ↔ Bit M h g r v n)

def Failure (M : ZFCModel.{0}) (o h t r b : M.obj) :=
  ∃ i j k l, M.mem i o ∧ j = M.succ i ∧ M.atPair b i k ∧ M.atPair b j l ∧ ¬Bit M h t r l k

def Challenge (M : ZFCModel.{0}) (o e h t g u v A c f x y a b : M.obj) :=
  ∃ r w n, Split M o e h a r w ∧ M.atPair b e n ∧
    Test M A c f e r w n ∧ Arguments M h g u v r x y n ∧ Failure M o h t r b

theorem dChallenge (M : ZFCModel.{0}) (o e h t g u v A c f x y a b : Nat) :
    M.D (fun s => Challenge M (s o) (s e) (s h) (s t) (s g) (s u) (s v)
      (s A) (s c) (s f) (s x) (s y) (s a) (s b)) := by
  unfold Challenge Arguments Failure
  repeat first | apply dSplit | apply dTest | apply dBit | apply ZFCModel.D.succEq |
    apply ZFCModel.D.atom | apply ZFCModel.D.atPair | apply ZFCModel.D.neg |
    apply ZFCModel.D.iff | apply ZFCModel.D.some | apply ZFCModel.D.both

def Search (M : ZFCModel.{0}) (h t g u v D x y : M.obj) :=
  ∃ r R, real M r ∧ M.mem r D ∧ M.Rel M.omega M.omega R (Bit M h t r) ∧
    Founded M R ∧ ∀ n, M.mem n M.omega → Arguments M h g u v r x y n

theorem failure_iff (d : M.Rel M.omega M.omega R (Bit M h t r)) (mb : M.Map b M.omega M.omega) :
    Failure M M.omega h t r b ↔ Breaks M R b := by
  constructor
  · rintro ⟨i,j,k,l,hi,rfl,s,w,z⟩
    rw [←map_at mb s,←map_at mb w] at z
    exact ⟨_,hi,fun q => z ((d.2 _ _ (mb.2 _ (M.laws.infinity.1.2 _ hi)).1 (mb.2 _ hi).1).mp q)⟩
  rintro ⟨i,hi,m⟩
  obtain ⟨x,s⟩ := mb.2 _ hi
  obtain ⟨y,w⟩ := mb.2 _ (M.laws.infinity.1.2 _ hi)
  exact ⟨i,_,_,_,hi,rfl,s,w,fun z => m ((d.2 _ _ y x).mpr z)⟩

theorem search_iff (p : Pairing M h) (d : Reader M D A c f) (t g u v x y : M.obj) :
    Search M h t g u v D x y ↔
    ∃ a, M.Map a M.omega M.omega ∧ ∀ b, M.Map b M.omega M.omega →
      Challenge M M.omega M.empty h t g u v A c f x y a b := by
  have z := M.laws.infinity.1.1
  constructor
  · rintro ⟨r,R,hr,k,l,w,m⟩
    obtain ⟨s,ms,test⟩ := (d r hr).mp k
    obtain ⟨a,ma,q⟩ := pack p hr ms
    refine ⟨a,ma,fun b mb => ?_⟩
    obtain ⟨hn,i⟩ := mb.2 _ z
    exact ⟨r,s,_,q,i,test _ hn,m _ hn,(failure_iff l mb).mpr ((breaks_iff _ _).mp w b mb)⟩
  rintro ⟨a,ma,H⟩
  obtain ⟨r,s,q⟩ := split p ma
  obtain ⟨R,l⟩ := decode M h t r
  have hr : real M r := (M.laws.power_spec _ _).mpr q.2.1
  have test (b) (mb : M.Map b M.omega M.omega) :
      Test M A c f M.empty r s (M.app b M.empty) ∧
      Arguments M h g u v r x y (M.app b M.empty) ∧ Breaks M R b := by
    obtain ⟨r',s',n,q',k,j,m,w⟩ := H b mb
    obtain ⟨rfl,rfl⟩ := split_unique p ma q q'
    rw [map_at mb k]
    exact ⟨j,m,(failure_iff l mb).mp w⟩
  have atn (n) (hn : M.mem n M.omega) :
      Test M A c f M.empty r s n ∧ Arguments M h g u v r x y n := by
    obtain ⟨b,mb,e⟩ := const_challenge hn
    rw [←e]
    exact ⟨(test b mb).1,(test b mb).2.1⟩
  exact ⟨r,R,hr,(d r hr).mpr ⟨s,q.1,fun _ n => (atn _ n).1⟩,l,
    (breaks_iff _ _).mpr (fun _ m => (test _ m).2.2),fun _ n => (atn _ n).2⟩

end IU13B.ModelBT.Wadge.Projective.Candidate
