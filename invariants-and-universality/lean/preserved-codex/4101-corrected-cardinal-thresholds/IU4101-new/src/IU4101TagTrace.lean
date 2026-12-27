import IU4101SignedUp
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]
universe v
variable {U : Type v} [Membership U U] {i : U → V}

/-- Agreement on the graph at old arguments only. Neither equality
of the full graphs nor surjectivity onto new codes is required. -/
def Along (i : U → V) (f : U) (g : V) :=
  ∀ x y, val g (i x) y ↔ ∃ z, val f x z ∧ i z = y

theorem alongUp {f x z : U} {g : V} (t : Along i f g) (v : val f x z) :
    val g (i x) (i z) := (t x _).mpr ⟨z,v,rfl⟩

theorem pairBack (e : Initial i) {p : U} {x y : V} (s : pair (i p) x y) :
    ∃ a b, pair p a b ∧ i a = x ∧ i b = y := by
  obtain ⟨d,f,u,v,m⟩ := s
  obtain ⟨d',_,rfl⟩ := (e.down p d).mp ((m d).mpr (.inl rfl))
  obtain ⟨f',_,rfl⟩ := (e.down p f).mp ((m f).mpr (.inr rfl))
  obtain ⟨a,_,rfl⟩ := (e.down d' x).mp ((u x).mpr (.inl rfl))
  obtain ⟨b,_,rfl⟩ := (e.down f' y).mp ((v y).mpr (.inr rfl))
  exact ⟨a,b,⟨d',f',(e.twoAbs _ _ _).mp u,(e.twoAbs _ _ _).mp v,
    (e.twoAbs _ _ _).mp m⟩,rfl,rfl⟩

theorem pastUp (e : Initial i) {p l t : U} (s : past p l t) : past (i p) (i l) (i t) := by
  intro x
  constructor
  · intro h
    obtain ⟨q,m,rfl⟩ := (e.down _ _).mp h
    obtain ⟨a,k,b,y,c⟩ := (s q).mp m
    exact ⟨(e.mem _ _).mpr a,i k,(e.mem _ _).mpr b,i y,e.pairUp c⟩
  · rintro ⟨h,k,b,y,c⟩
    obtain ⟨q,m,rfl⟩ := (e.down _ _).mp h
    obtain ⟨a,d,pr,rfl,rfl⟩ := pairBack e c
    exact (e.mem _ _).mpr ((s q).mpr ⟨m,a,(e.mem _ _).mp b,d,pr⟩)

theorem parentUp (e : Initial i) {P k r n : U} (h : ParentCoord P k r n) :
    ParentCoord (i P) (i k) (i r) (i n) := by
  obtain ⟨x,u,v⟩ := h
  exact ⟨i x,e.valUp u,e.pairUp v⟩

theorem parentBack (e : Initial i) {P k : U} {r n : V} (h : ParentCoord (i P) (i k) r n) :
    ∃ a b, ParentCoord P k a b ∧ i a = r ∧ i b = n := by
  obtain ⟨x,u,v⟩ := h
  obtain ⟨y,k',rfl⟩ := e.value u
  obtain ⟨a,b,l,rfl,rfl⟩ := pairBack e v
  exact ⟨a,b,⟨y,k',l⟩,rfl,rfl⟩

theorem tupleUp (e : Initial i) {p r j x : U} (q : TagTuple p r j x) :
    TagTuple (i p) (i r) (i j) (i x) := by
  obtain ⟨a,s,m⟩ := q
  exact ⟨i a,e.pairUp s,e.pairUp m⟩

theorem parentCodeAbs (H : ZF V) (h : ZF U) (e : Initial i)
    {M P R k j : U} {M' : V} (m : Along i M M') (y : V) :
    ParentCode M' (i P) (i R) (i k) (i j) y ↔ ∃ z, ParentCode M P R k j z ∧ i z = y := by
  constructor
  · rintro ⟨r,n,g,x,p,u,v,a,t,b⟩
    obtain ⟨l,s,c,rfl,rfl⟩ := parentBack e u
    obtain ⟨f,d,rfl⟩ := e.value v
    obtain ⟨q,w,rfl⟩ := e.value a
    obtain ⟨p',t'⟩ := tupleExists h l j q
    have eq := tupleEq H t (tupleUp e t')
    subst p
    obtain ⟨z,z',rfl⟩ := (m _ _).mp b
    exact ⟨z,⟨l,s,f,q,p',c,d,w,t',z'⟩,rfl⟩
  · rintro ⟨z,⟨r,n,g,x,p,u,v,a,t,b⟩,rfl⟩
    exact ⟨i r,i n,i g,i x,i p,parentUp e u,e.valUp v,e.valUp a,tupleUp e t,alongUp m b⟩

theorem markerAbs (H : ZF V) (h : ZF U) (e : Initial i)
    {M P R g f d k j : U} {M' g' f' : V} (m : Along i M M') (u : Along i g g') (v : Along i f f')
    (y : V) : SlotMarker M' (i P) (i R) g' f' (i d) (i k) (i j) y ↔
      ∃ z, SlotMarker M P R g f d k j z ∧ i z = y := by
  constructor
  · rintro (⟨no,t⟩|⟨p,c,t⟩)
    · cases t with
      | root a b =>
        obtain ⟨x,r,rfl⟩ := (v _ _).mp a
        obtain ⟨z,s,rfl⟩ := (v _ _).mp b
        exact ⟨z,.inl ⟨fun ⟨_,_,l⟩ => no ⟨_,_,parentUp e l⟩,.root r s⟩,rfl⟩
    · obtain ⟨p',c',rfl⟩ := (parentCodeAbs H h e m _).mp c
      cases t with
      | child a b =>
        obtain ⟨x,r,rfl⟩ := (u _ _).mp a
        obtain ⟨z,s,rfl⟩ := (v _ _).mp b
        exact ⟨z,.inr ⟨p',c',.child r s⟩,rfl⟩
  · rintro ⟨z,⟨no,t⟩|⟨p,c,t⟩,rfl⟩
    · cases t with
      | root a b =>
        refine .inl ⟨?_,.root (alongUp v a) (alongUp v b)⟩
        rintro ⟨_,_,q⟩
        obtain ⟨r,n,l,_⟩ := parentBack e q
        exact no ⟨r,n,l⟩
    · cases t with
      | child a b =>
        exact .inr ⟨i p,(parentCodeAbs H h e m _).mpr ⟨p,c,rfl⟩,
          .child (alongUp u a) (alongUp v b)⟩
end IU4101.Charts
