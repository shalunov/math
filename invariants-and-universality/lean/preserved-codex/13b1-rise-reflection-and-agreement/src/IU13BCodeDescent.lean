import IU13BCodeRepresent

namespace IU13B.ModelBT.Wadge.Projective.SyntaxTree
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU16410.ZFCModel.Bank13B2
open Line.Lz
variable {M E : ZFCModel.{0}} {o X U V A B D H R T Y W P J S Z F K L : M.obj}
  {a b c d e f g h i j k l m n r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


variable (e : Inclusion M E) {Q : E.obj}

theorem bit_image (p : Pairing M h) (ht : M.mem t M.omega)
    (hi : M.mem i M.omega) (hj : M.mem j M.omega) :
    Candidate.Bit E (e.j h) (e.j t) (e.j r) (e.j i) (e.j j) ↔ Candidate.Bit M h t r i j := by
  obtain ⟨z,_,k⟩ := Candidate.slot_total p ht hi hj
  have l : Candidate.Slot E (e.j h) (e.j t) (e.j i) (e.j j) (e.j z) := by
    obtain ⟨_,q,_,rfl,a,rfl,b⟩ := k
    exact ⟨_,_,_,(e.ordered _ _),(e.graph _ _ _).mpr a,(e.ordered _ _),(e.graph _ _ _).mpr b⟩
  exact (Candidate.read (pairing_image e p) l).trans ((e.mem _ _).trans (Candidate.read p k).symm)

def Match (e : Inclusion M E) (R : M.obj) (Q : E.obj) :=
  ∀ i j, M.mem i M.omega → M.mem j M.omega →
    (E.atPair Q (e.j i) (e.j j) ↔ M.atPair R i j)

theorem descend (v : Candidate.Founded E Q) (k : Match e R Q) : Candidate.Founded M R := by
  rintro D d ⟨i,j⟩
  have l := IU13B1.Large.sub_image e d
  rw [e.natural] at l
  obtain ⟨a,c,m⟩ := v _ l ⟨_,(e.mem _ _).mpr j⟩
  obtain ⟨b,h,rfl⟩ := (e.members _ _).mp c
  exact ⟨b,h,fun _ w p => m _ ((e.mem _ _).mpr w) ((k _ _ (d _ w) (d _ h)).mpr p)⟩

theorem lift_value (k : Match e R Q) (r : Candidate.Val M M.omega R i a) :
    Candidate.Val E E.omega Q (e.j i) (e.j a) := by
  obtain ⟨f,c,m⟩ := r
  refine ⟨e.j f,?_,(e.graph _ _ _).mpr m⟩
  intro j y n t
  obtain ⟨v,_,eq⟩ := (e.members _ _).mp t
  obtain ⟨p,x,rfl,rfl,_⟩ := Rank.Successor.pull_pair (e := e) eq
  rw [←e.natural,e.mem] at n
  obtain ⟨b,d⟩ := c p x n ((e.graph _ _ _).mp t)
  constructor
  · intro z h l
    rw [←e.natural] at h
    obtain ⟨q,u,rfl⟩ := (e.members _ _).mp h
    obtain ⟨w,s,o⟩ := b q u ((k _ _ u n).mp l)
    exact ⟨_,(e.graph _ _ _).mpr s,(e.mem _ _).mpr o⟩
  intro z h
  obtain ⟨w,u,rfl⟩ := (e.members _ _).mp h
  obtain ⟨q,o,s,v⟩ := d w u
  exact ⟨e.j q,by rw [←e.natural,e.mem]; exact o,(k _ _ o n).mpr s,(e.graph _ _ _).mpr v⟩

end IU13B.ModelBT.Wadge.Projective.SyntaxTree
