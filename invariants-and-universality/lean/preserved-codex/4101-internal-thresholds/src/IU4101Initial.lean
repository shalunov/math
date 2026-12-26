import IU4101Transfer
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]
universe v
variable {U : Type v} [Membership U U]

namespace Initial
variable {i : U → V}

theorem twoAbs (J : Initial i) (a x y : U) :
    two (i a) (i x) (i y) ↔ two a x y := by
  constructor
  · intro h z
    exact (J.mem z a).symm.trans ((h (i z)).trans
      (or_congr ⟨J.one z x,congrArg i⟩ ⟨J.one z y,congrArg i⟩))
  · intro h z
    refine (J.down a z).trans ⟨?_,?_⟩
    · rintro ⟨u,m,rfl⟩
      exact ((h u).mp m).elim (fun e => .inl (congrArg i e)) (fun e => .inr (congrArg i e))
    · rintro (e|e)
      · exact ⟨x,(h x).mpr (.inl rfl),e.symm⟩
      · exact ⟨y,(h y).mpr (.inr rfl),e.symm⟩

theorem back (J : Initial i) {f : U} {x y : V} (m : val (i f) x y) :
    ∃ a b, val f a b ∧ i a = x ∧ i b = y := by
  obtain ⟨p,hp,u,v,l,r,t⟩ := m
  obtain ⟨q,hq,e⟩ := (J.down f p).mp hp
  subst p
  obtain ⟨s,_,e⟩ := (J.down q u).mp ((t u).mpr (.inl rfl))
  subst u
  obtain ⟨d,_,e⟩ := (J.down q v).mp ((t v).mpr (.inr rfl))
  subst v
  obtain ⟨a,_,e⟩ := (J.down d x).mp ((r x).mpr (.inl rfl))
  subst x
  obtain ⟨b,_,e⟩ := (J.down d y).mp ((r y).mpr (.inr rfl))
  subst y
  exact ⟨a,b,⟨q,hq,s,d,(J.twoAbs s a a).mp l,(J.twoAbs d a b).mp r,
    (J.twoAbs q s d).mp t⟩,rfl,rfl⟩

theorem value (J : Initial i) {f x : U} {y : V} (m : val (i f) (i x) y) :
    ∃ b, val f x b ∧ i b = y := by
  obtain ⟨a,b,h,e,k⟩ := J.back m
  have eq := J.one a x e
  subst a
  exact ⟨b,h,k⟩

theorem valAbs (J : Initial i) (f x y : U) : val (i f) (i x) (i y) ↔ val f x y := by
  refine ⟨fun m => ?_,J.valUp⟩
  obtain ⟨b,h,e⟩ := J.value m
  exact J.one b y e ▸ h

theorem relAbs (J : Initial i) (f j x y : U) :
    rel (i f) (i j) (i x) (i y) ↔ rel f j x y := by
  constructor
  · rintro ⟨r,h,k⟩
    obtain ⟨t,m,e⟩ := J.value h
    subst r
    exact ⟨t,m,(J.valAbs t x y).mp k⟩
  · rintro ⟨r,h,k⟩
    exact ⟨i r,J.valUp h,J.valUp k⟩

theorem rowAbs (J : Initial i) (f j x : U) :
    row (i f) (i j) (i x) ↔ row f j x := by
  constructor
  · rintro ⟨r,h,k⟩
    obtain ⟨t,m,e⟩ := J.value h
    subst r
    exact ⟨t,m,(J.mem x t).mp k⟩
  · rintro ⟨r,h,k⟩
    exact ⟨i r,J.valUp h,(J.mem _ _).mpr k⟩

theorem rowBack (J : Initial i) {f j : U} {x : V} (r : row (i f) (i j) x) :
    ∃ y, row f j y ∧ i y = x := by
  obtain ⟨t,h,k⟩ := r
  obtain ⟨p,l,e⟩ := J.value h
  subst t
  obtain ⟨y,m,u⟩ := (J.down p x).mp k
  exact ⟨y,⟨p,l,m⟩,u⟩

theorem voidAbs (J : Initial i) (x : U) : void (i x) ↔ void x := by
  refine ⟨fun h y k => h (i y) ((J.mem _ _).mpr k),fun h z m => ?_⟩
  obtain ⟨y,k,_⟩ := (J.down x z).mp m
  exact h y k

theorem succAbs (J : Initial i) (x y : U) : succ (i x) (i y) ↔ succ x y := by
  constructor
  · intro h z
    exact (J.mem z y).symm.trans ((h (i z)).trans
      (or_congr (J.mem z x) ⟨J.one z x,congrArg i⟩))
  · intro h z
    constructor
    · intro m
      obtain ⟨s,k,e⟩ := (J.down y z).mp m
      subst z
      exact ((h s).mp k).elim (fun l => .inl ((J.mem _ _).mpr l)) (fun l => .inr (congrArg i l))
    · rintro (m|m)
      · obtain ⟨s,k,e⟩ := (J.down x z).mp m
        subst z
        exact (J.mem _ _).mpr ((h s).mpr (.inl k))
      · subst z
        exact (J.mem _ _).mpr ((h x).mpr (.inr rfl))

theorem succBack (J : Initial i) {y : U} {x : V} (h : succ x (i y)) :
    ∃ z, succ z y ∧ i z = x := by
  obtain ⟨z,_,e⟩ := (J.down y x).mp ((h x).mpr (.inr rfl))
  subst x
  exact ⟨z,(J.succAbs z y).mp h,rfl⟩

theorem limAbs (J : Initial i) (x : U) : lim (i x) ↔ lim x := by
  refine and_congr (not_congr (J.voidAbs x)) (not_congr ⟨?_,?_⟩)
  · rintro ⟨y,h⟩
    obtain ⟨z,k,_⟩ := J.succBack h
    exact ⟨z,k⟩
  · rintro ⟨z,k⟩
    exact ⟨i z,(J.succAbs z x).mpr k⟩

theorem graphUp (J : Initial i) {f : U} {A D : U → Prop} {A' D' : V → Prop}
    (g : graph f A D) (a : ∀ x, A x → A' (i x)) (d : ∀ y, D y → D' (i y))
    (cover : ∀ z, A' z → ∃ x, A x ∧ i x = z) : graph (i f) A' D' := by
  constructor
  · intro p h
    obtain ⟨q,k,e⟩ := (J.down f p).mp h
    subst p
    obtain ⟨x,y,u,v,w⟩ := g.1 q k
    exact ⟨i x,i y,a x u,d y v,J.pairUp w⟩
  · intro z h
    obtain ⟨x,u,e⟩ := cover z h
    subst z
    obtain ⟨y,hy⟩ := g.2 x u
    refine ⟨i y,fun v => ⟨?_,fun l => l.symm ▸ J.valUp ((hy y).mpr rfl)⟩⟩
    intro m
    obtain ⟨r,k,t⟩ := J.value m
    exact t.symm.trans (congrArg i ((hy r).mp k))

theorem hitAbs (J : Initial i) (E j x y : U) :
    hit (i E) (i j) (i x) (i y) ↔ hit E j x y := by
  constructor
  · intro h k u m
    obtain ⟨l,v,g,r⟩ := h _ _ (J.valUp m)
    obtain ⟨b,c,t,p,q⟩ := J.back g
    subst l v
    exact ⟨b,c,t,(J.relAbs E j u c).mp r⟩
  · intro h k u m
    obtain ⟨b,c,t,p,q⟩ := J.back m
    subst k u
    obtain ⟨l,v,g,r⟩ := h b c t
    exact ⟨i l,i v,J.valUp g,(J.relAbs E j c v).mpr r⟩

theorem relBack (J : Initial i) {L j : U} {k h : V} (r : rel (i L) (i j) k h) :
    ∃ a b, rel L j a b ∧ i a = k ∧ i b = h := by
  obtain ⟨l,m,n⟩ := r
  obtain ⟨s,t,e⟩ := J.value m
  subst l
  obtain ⟨a,b,v,p,q⟩ := J.back n
  exact ⟨a,b,⟨s,t,v⟩,p,q⟩

theorem sameAbs (J : Initial i) (L E j x y : U) :
    same (i L) (i E) (i j) (i x) (i y) ↔ same L E j x y := by
  refine or_congr (and_congr (J.voidAbs j) ⟨J.one x y,congrArg i⟩)
    (or_congr ?_ (and_congr (J.limAbs j) ?_))
  · constructor
    · rintro ⟨k,h,l,m⟩
      obtain ⟨z,u,t⟩ := J.succBack h
      subst k
      exact ⟨z,u,(J.hitAbs _ _ _ _).mp l,(J.hitAbs _ _ _ _).mp m⟩
    · rintro ⟨z,u,l,m⟩
      exact ⟨i z,(J.succAbs _ _).mpr u,(J.hitAbs _ _ _ _).mpr l,(J.hitAbs _ _ _ _).mpr m⟩
  · constructor
    · intro m k b r s a u v
      exact (J.relAbs _ _ _ _).mp (m _ _ _ _ ((J.relAbs _ _ _ _).mpr a)
        (J.valUp u) (J.valUp v))
    · intro m k b r s a u v
      obtain ⟨t,l,g,e,n⟩ := J.relBack a
      subst k b
      obtain ⟨p,h,o⟩ := J.value u
      obtain ⟨q,d,w⟩ := J.value v
      subst r s
      exact (J.relAbs _ _ _ _).mpr (m t l p q g h d)

theorem codeUp (J : Initial i) {w L C j x : U} (h : code w L C j x) :
    code (i w) (i L) (i C) (i j) (i x) := by
  rcases h with ⟨z,g⟩|⟨k,h,g⟩|⟨l,g,t⟩
  · refine .inl ⟨(J.voidAbs j).mpr z,J.graphUp g (fun _ m => (J.mem _ _).mpr m)
      ?_ (fun z => (J.down w z).mp)⟩
    rintro b (p|⟨a,k,m⟩)
    · exact .inl ((J.voidAbs b).mpr p)
    · exact .inr ⟨i a,(J.voidAbs a).mpr k,(J.succAbs _ _).mpr m⟩
  · exact .inr (.inl ⟨i k,(J.succAbs _ _).mpr h,J.graphUp g
      (fun _ m => (J.mem _ _).mpr m) (fun _ m => (J.rowAbs _ _ _).mpr m) (fun z => (J.down w z).mp)⟩)
  · refine .inr (.inr ⟨(J.limAbs j).mpr l,J.graphUp g ?_ (fun _ _ => trivial) ?_,?_⟩)
    · rintro k ⟨b,u⟩
      exact ⟨i b,(J.relAbs _ _ _ _).mpr u⟩
    · rintro k ⟨b,u⟩
      obtain ⟨a,c,v,e,_⟩ := J.relBack u
      exact ⟨a,⟨c,v⟩,e⟩
    · intro k b u r v
      obtain ⟨a,c,m,e,d⟩ := J.relBack r
      subst k b
      obtain ⟨z,g',t'⟩ := J.value v
      subst u
      exact (J.rowAbs _ _ _).mpr (t a c z m g')
end Initial
end IU4101
