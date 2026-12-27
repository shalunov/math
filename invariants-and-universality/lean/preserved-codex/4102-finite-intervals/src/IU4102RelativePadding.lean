import IU4102RelativeParents
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def TaggedRow (w C b g h S f x y : V) : Prop :=
  ∃ m, val h x m ∧ PaddedOutput w C b S f g m y

def taggedRowF (w C b g h S f x y : Nat) : F :=
  ex (both (valF (h+1) (x+1) 0)
    (paddedOutputF (w+1) (C+1) (b+1) (S+1) (f+1) (g+1) 0 (y+1)))

theorem taggedRowS (s : Nat → V) (w C b g h S f x y : Nat) :
    sat (taggedRowF w C b g h S f x y) s ↔
      TaggedRow (s w) (s C) (s b) (s g) (s h) (s S) (s f) (s x) (s y) := by
  simp only [taggedRowF,TaggedRow,exS,andS,valS,paddedOutputS,push]

theorem taggedRowExists (H : ZF V)
    {w a L C E Q b d g h f x : V} (hw : omega w) (tw : tower w a L C E Q)
    (da : le d a) (bd : succ b d) (tag : BinaryRankTags C E b g h)
    (gf : RankedRoster w C b f) (cx : row C b x) (S : V) :
    ∃ y, row C d y ∧ ∀ z, TaggedRow w C b g h S f x z ↔ z = y := by
  obtain ⟨m,xm⟩ := total tag.second cx
  obtain ⟨y,gy,ey⟩ := paddedGraph (S := S) H hw gf tag.first (typed tag.second xm).2
  refine ⟨y,(successorDiagramRow H tw da bd y).mpr gy,fun z =>
    ⟨?_,fun e => e.symm ▸ (show TaggedRow w C b g h S f x y from ⟨m,xm,gy,ey⟩)⟩⟩
  rintro ⟨m',xm',gz,ez⟩
  have e := unique tag.second xm' xm
  subst m'
  exact graphValUnique H gz gy fun k p => (ez k p).trans (ey k p).symm

theorem taggedRowExact (H : ZF V)
    {w a L C E Q b d g h S T f r x y p q : V} (hw : omega w) (ha : ord a)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (da : le d a) (bd : succ b d) (tag : BinaryRankTags C E b g h)
    (sw : sub S w) (tw' : sub T w) (gf : RankedRoster w C b f) (gr : RankedRoster w C b r)
    (left : TaggedRow w C b g h S f x p) (right : TaggedRow w C b g h T r y q) :
    rel E d p q ↔ SelectedMatch E b S T f r ∧ SelectedMatch E b T S r f ∧ rel E b x y := by
  obtain ⟨m,xm,gp,ep⟩ := left
  obtain ⟨n,yn,gq,eq⟩ := right
  have sym := (towerEquiv H tw lad ha (.inl (subOfLe ha da b (succMem bd)))).2.1
  have fw := paddedMarkerHit hw sw tw' tag.first gf gr sym tag.firstEq
    (fun u v uv => tag.apart u x v m uv xm) (fun u v uv => tag.apart u y v n uv yn) ep eq
  have rv := paddedMarkerHit hw tw' sw tag.first gr gf sym tag.firstEq
    (fun u v uv => tag.apart u y v n uv yn) (fun u v uv => tag.apart u x v m uv xm) eq ep
  have parent := tag.secondEq x y m n xm yn
  refine (successorRosterKernel H tw da bd gp gq).trans ⟨?_,?_⟩
  · rintro ⟨pq,qp⟩
    exact ⟨(fw.mp pq).1,(rv.mp qp).1,parent.mp (fw.mp pq).2⟩
  · rintro ⟨l,r',xy⟩
    exact ⟨fw.mpr ⟨l,parent.mpr xy⟩,rv.mpr ⟨r',sym m n (parent.mpr xy)⟩⟩

def RecodedSlot (w C b g h i m n D k x : V) : Prop :=
  ∃ masks S f r p, val D i masks ∧ val masks k S ∧ val m D f ∧ val n D r ∧ val r k p ∧
    TaggedRow w C b g h S f p x

def recodedSlotF (w C b g h i m n D k x : Nat) : F :=
  ex <| ex <| ex <| ex <| ex <| both (valF (D+5) (i+5) 4) <| both (valF 4 (k+5) 3) <|
    both (valF (m+5) (D+5) 2) <| both (valF (n+5) (D+5) 1) <| both (valF 1 (k+5) 0)
      (taggedRowF (w+5) (C+5) (b+5) (g+5) (h+5) 3 2 0 (x+5))

theorem recodedSlotS (s : Nat → V) (w C b g h i m n D k x : Nat) :
    sat (recodedSlotF w C b g h i m n D k x) s ↔
      RecodedSlot (s w) (s C) (s b) (s g) (s h) (s i) (s m) (s n) (s D) (s k) (s x) := by
  simp only [recodedSlotF,RecodedSlot,exS,andS,valS,taggedRowS,push]

theorem recodeSlots (H : ZF V)
    {w a L C E Q X Z i j b d g h m n : V}
    (hw : omega w) (tw : tower w a L C E Q)
    (raw : ∀ D, D ∈ X ↔ RawAddressData w a D) (zx : sub Z X)
    (ia : i ∈ a) (ji : succ j i) (da : le d a) (bd : succ b d) (tag : BinaryRankTags C E b g h)
    (gm : SlotMap w Z C b m) (gn : SlotMap w Z C b n) :
    ∃ l, SlotMap w Z C d l ∧ ∀ D f k x, val l D f → val f k x → RecodedSlot w C b g h i m n D k x := by
  refine codedBank H (RecodedSlot w C b g h i m n) (recodedSlotF 3 4 5 6 7 8 9 10 2 1 0)
    (push w (push C (push b (push g (push h (push i (push m fun _ => n)))))))
    (by intros; simp only [recodedSlotS,push]) ?_
  intro D k dz kw
  have rd := (raw D).mp (zx D dz)
  obtain ⟨masks,im⟩ := total rd.family ia
  have mask := rd.successor i j masks im ji
  obtain ⟨S,ks⟩ := total mask kw
  obtain ⟨f,df⟩ := total gm dz
  obtain ⟨r,dr⟩ := total gn dz
  obtain ⟨p,kp⟩ := total (typed gn dr).2 kw
  obtain ⟨x,cx,ex'⟩ := taggedRowExists H hw tw da bd tag (typed gm df).2 (typed (typed gn dr).2 kp).2 S
  refine ⟨x,cx,fun y => ⟨?_,fun e => ⟨masks,S,f,r,p,im,ks,df,dr,kp,(ex' y).mpr e⟩⟩⟩
  rintro ⟨masks',S',f',r',p',im',ks',df',dr',kp',t⟩
  have e := unique rd.family im' im
  have e' := unique gm df' df
  have e'' := unique gn dr' dr
  subst masks'; subst f'; subst r'
  exact (ex' y).mp ((unique mask ks' ks) ▸ (unique (typed gn dr).2 kp' kp) ▸ t)

end IU4102.Native
