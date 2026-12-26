import IU4101Transport
import IU4103Formulas
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

theorem irref (H : ZF V) (x : V) : x ∉ x := by
  obtain ⟨s,h⟩ := H.2.2.2.1 x x
  have hx := (h x).mpr (.inl rfl)
  obtain ⟨y,k,b⟩ := H.2.1 s (fun d => d x hx)
  have e : y = x := ((h y).mp k).elim id id
  subst y
  exact fun m => b x m hx

theorem succUniq (H : ZF V) {i j k : V} (h : succ j i) (g : succ k i) : j = k := by
  rcases (g j).mp ((h j).mpr (.inr rfl)) with l|l
  · rcases (h k).mp ((g k).mpr (.inr rfl)) with r|r
    · obtain ⟨s,t⟩ := H.2.2.2.1 j k
      have u := (t j).mpr (.inl rfl)
      have v := (t k).mpr (.inr rfl)
      obtain ⟨x,hx,b⟩ := H.2.1 s (fun d => d j u)
      rcases (t x).mp hx with e|e
      · subst x; exact (b k r v).elim
      · subst x; exact (b j l u).elim
    · exact r.symm
  · exact l

theorem relSame (H : ZF V) {w a L C E Q i x y : V}
    (T : tower w a L C E Q) (hi : le i a) :
    rel E i x y ↔ row C i x ∧ row C i y ∧ same L E i x y := by
  constructor
  · rintro ⟨r,h,p,hp,k⟩
    obtain ⟨u,v,m,n,b,s⟩ := ((T.2.2.2 i hi).2.1 p).mp ⟨r,h,hp⟩
    obtain ⟨rfl,rfl⟩ := pairInj k b
    exact ⟨m,n,s⟩
  · rintro ⟨u,v,s⟩
    obtain ⟨p,k⟩ := pairExists H x y
    obtain ⟨r,h,hp⟩ := ((T.2.2.2 i hi).2.1 p).mpr ⟨x,y,u,v,k,s⟩
    exact ⟨r,h,p,hp,k⟩

def EquivAt (C E i : V) :=
  (∀ x, row C i x → rel E i x x) ∧ (∀ x y, rel E i x y → rel E i y x) ∧
  ∀ x y z, rel E i x y → rel E i y z → rel E i x z

def equivF (C E i : Nat) :=
  both (.all (.imp (rowF (C+1) (i+1) 0) (relF (E+1) (i+1) 0 0)))
    (both (.all (.all (.imp (relF (E+2) (i+2) 1 0) (relF (E+2) (i+2) 0 1))))
      (.all (.all (.all (.imp (relF (E+3) (i+3) 2 1)
        (.imp (relF (E+3) (i+3) 1 0) (relF (E+3) (i+3) 2 0)))))))
theorem equivS (s : Nat → V) (C E i : Nat) :
    sat (equivF C E i) s ↔ EquivAt (s C) (s E) (s i) := by
  simp only [equivF,EquivAt,andS,rowS,relS,sat,push]

theorem equivStep (H : ZF V) {w a L C E Q i : V}
    (T : tower w a L C E Q) (lad : ladder w a L) 
    (hi : le i a) (ih : ∀ j, j ∈ i → EquivAt C E j) : EquivAt C E i := by
  have rs (x y : V) := relSame (x:=x) (y:=y) H T hi
  have cs := (T.2.2.2 i hi).1
  have low (k j : V) (h : rel L i k j) : j ∈ i := by
    obtain ⟨l,v,r⟩ := h
    rcases lad.2 i l v with m|m
    · exact (typed m.1 r).2
    · exact (typed m.1 r).2
  by_cases z : void i
  · have r (x y : V) : rel E i x y ↔ row C i x ∧ row C i y ∧ x = y := by
      refine (rs x y).trans (and_congr_right fun _ => and_congr_right fun _ => ?_)
      refine ⟨?_,fun e => .inl ⟨z,e⟩⟩
      rintro (h|⟨j,t,_⟩|⟨h,_⟩)
      · exact h.2
      · exact (z j ((t j).mpr (.inr rfl))).elim
      · exact (h.1 z).elim
    refine ⟨fun x hx => (r x x).mpr ⟨hx,hx,rfl⟩,?_,?_⟩
    · intro x y h
      obtain ⟨u,v,e⟩ := (r x y).mp h
      exact (r y x).mpr ⟨v,u,e.symm⟩
    · intro x y t h k
      exact (r x t).mpr ⟨((r x y).mp h).1,((r y t).mp k).2.1,
        ((r x y).mp h).2.2.trans ((r y t).mp k).2.2⟩
  by_cases s : ∃ j, succ j i
  · obtain ⟨j,hj⟩ := s
    have ji := (hj j).mpr (.inr rfl)
    have hj' := ih j ji
    have g (x : V) (hx : row C i x) : graph x (el w) (row C j) := by
      rcases (cs x).mp hx with h|⟨k,u,v⟩|h
      · exact (z h.1).elim
      · exact (succUniq H u hj) ▸ v
      · exact (h.1.2 ⟨j,hj⟩).elim
    have r (x y : V) (h : rel E i x y) : hit E j x y ∧ hit E j y x := by
      rcases ((rs x y).mp h).2.2 with m|⟨k,u,v⟩|m
      · exact (z m.1).elim
      · exact (succUniq H u hj) ▸ v
      · exact (m.1.2 ⟨j,hj⟩).elim
    have trH (x y t : V) (u : hit E j x y) (v : hit E j y t) : hit E j x t := by
      intro k d e
      obtain ⟨l,b,p,q⟩ := u k d e
      obtain ⟨m,c,f,n⟩ := v l b p
      exact ⟨m,c,f,hj'.2.2 d b c q n⟩
    refine ⟨?_,?_,?_⟩
    · intro x hx
      have h : hit E j x x := fun k u v => ⟨k,u,v,hj'.1 u (typed (g x hx) v).2⟩
      exact (rs x x).mpr ⟨hx,hx,.inr (.inl ⟨j,hj,h,h⟩)⟩
    · intro x y h
      obtain ⟨u,v,_⟩ := (rs x y).mp h
      exact (rs y x).mpr ⟨v,u,.inr (.inl ⟨j,hj,(r x y h).2,(r x y h).1⟩)⟩
    · intro x y t h k
      exact (rs x t).mpr ⟨((rs x y).mp h).1,((rs y t).mp k).2.1,
        .inr (.inl ⟨j,hj,trH x y t (r x y h).1 (r y t k).1,
          trH t y x (r y t k).2 (r x y h).2⟩)⟩
  have li : lim i := ⟨z,s⟩
  have g (x : V) (hx : row C i x) :
      fam x (fun k => ∃ j, rel L i k j) ∧
      ∀ k j u, rel L i k j → val x k u → row C j u := by
    rcases (cs x).mp hx with h|⟨j,u,_⟩|h
    · exact (z h.1).elim
    · exact (s ⟨j,u⟩).elim
    · exact h.2
  have r (x y : V) (h : rel E i x y) :
      ∀ k j u v, rel L i k j → val x k u → val y k v → rel E j u v := by
    rcases ((rs x y).mp h).2.2 with m|⟨j,u,_⟩|m
    · exact (z m.1).elim
    · exact (s ⟨j,u⟩).elim
    · exact m.2
  refine ⟨?_,?_,?_⟩
  · intro x hx
    refine (rs x x).mpr ⟨hx,hx,.inr (.inr ⟨li,?_⟩)⟩
    intro k j u v a' b c
    have e := unique (g x hx).1 b c
    subst v
    exact (ih j (low k j a')).1 u ((g x hx).2 k j u a' b)
  · intro x y h
    obtain ⟨u,v,_⟩ := (rs x y).mp h
    refine (rs y x).mpr ⟨v,u,.inr (.inr ⟨li,?_⟩)⟩
    exact fun k j d b m l n => (ih j (low k j m)).2.1 _ _ (r x y h k j b d m n l)
  · intro x y t h m
    obtain ⟨u,v,_⟩ := (rs x y).mp h
    refine (rs x t).mpr ⟨u,((rs y t).mp m).2.1,.inr (.inr ⟨li,?_⟩)⟩
    intro k j d b l n o
    obtain ⟨p,hp⟩ := total (g y v).1 (show ∃ i', rel L i k i' from ⟨j,l⟩)
    exact (ih j (low k j l)).2.2 d p b (r x y h k j d p l n hp) (r y t m k j p b l hp o)

/-- Internal induction. No induction on an external well-order is used. -/
theorem towerEquiv (H : ZF V) {w a L C E Q i : V}
    (T : tower w a L C E Q) (lad : ladder w a L) (ha : ord a)
    (hi : le i a) : EquivAt C E i := by
  obtain ⟨D,k⟩ := sep H a (fun j => ¬ EquivAt C E j) (.imp (equivF 1 2 0) .bot)
    (push C fun _ => E) (by intro; simp only [equivS,sat,push,Not])
  have empty : void D := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨j,hj,m⟩ := H.2.1 D ne
    obtain ⟨ja,bad⟩ := (k j).mp hj
    exact bad (equivStep H T lad (.inl ja) fun t tj =>
      Classical.byContradiction fun h => m t tj ((k t).mpr ⟨ha.1 j ja t tj,h⟩))
  exact equivStep H T lad hi fun j hj =>
    Classical.byContradiction fun h => empty j ((k j).mpr ⟨subOfLe ha hi j hj,h⟩)


/-- Graph of the actual class operation at every positive height. -/
theorem quotientMap (H : ZF V) {w a L C E Q i : V}
    (T : tower w a L C E Q) (lad : ladder w a L) (ha : ord a)
    (hi : le i a) (pos : ¬ void i) :
    ∃ q, graph q (row C i) (row Q i) ∧ onto q (row Q i) ∧
    (∀ x y, row C i x → row C i y → (kernel q x y ↔ rel E i x y)) ∧
    ∀ x A, val q x A → ∀ y, y ∈ A ↔ row C i y ∧ rel E i x y := by
  have eq := towerEquiv H T lad ha hi
  obtain ⟨D,hD⟩ := rowSet T.1 hi
  let P := fun x A : V => ∀ y, y ∈ A ↔ row C i y ∧ rel E i x y
  obtain ⟨q,g,e⟩ := makeGraph (B := row Q i) H ⟨D,hD⟩ P
    (ex (both (pairF 1 2 0) (.all (iffF (.mem 0 1) (both (rowF 4 5 0) (relF 6 5 3 0))))))
    (push C (push i fun _ => E))
    (by intros; simp only [P,exS,andS,pairS,iffS,rowS,relS,sat,push])
    (fun x A hx p => ((T.2.2.2 i hi).2.2 A).mpr (.inr ⟨pos,x,hx,p⟩)) (by
      intro x _
      obtain ⟨A,k⟩ := sep H D (rel E i x) (relF 1 2 3 0)
        (push E (push i fun _ => x)) (by intro; simp only [relS,push])
      have p : P x A := fun y => (k y).trans (and_congr_left fun _ => hD y)
      exact ⟨A,fun B => ⟨fun l => ext H fun y => (l y).trans (p y).symm,
        fun l => l.symm ▸ p⟩⟩)
  refine ⟨q,g,?_,?_,fun x A h => ((e x A).mp h).2⟩
  · intro A h
    rcases ((T.2.2.2 i hi).2.2 A).mp h with k|⟨_,x,hx,l⟩
    · exact (pos k.1).elim
    · exact ⟨x,(e x A).mpr ⟨hx,l⟩⟩
  · intro x y hx hy
    constructor
    · rintro ⟨A,l,r⟩
      exact ((((e x A).mp l).2 y).mp ((((e y A).mp r).2 y).mpr ⟨hy,eq.1 y hy⟩)).2
    · intro m
      obtain ⟨A,l⟩ := total g hx
      refine ⟨A,l,(e y A).mpr ⟨hy,fun z => (((e x A).mp l).2 z).trans ?_⟩⟩
      exact and_congr_right fun _ => ⟨eq.2.2 y x z (eq.2.1 x y m),eq.2.2 x y z m⟩

theorem zeroRow (H : ZF V) {w a L C E Q i : V}
    (T : tower w a L C E Q) (hi : le i a) (z : void i) :
    ∀ x, row Q i x ↔ x = i := by
  intro x
  refine (((T.2.2.2 i hi).2.2 x)).trans ⟨?_,fun h => .inl ⟨z,h.symm ▸ z⟩⟩
  rintro (k|k)
  · exact ext H fun y => ⟨fun h => (k.2 y h).elim,fun h => (z y h).elim⟩
  · exact (k.1 z).elim

theorem constantGraph (H : ZF V) {A B : V → Prop} (ha : internal A) {c : V} (hc : B c) :
    ∃ f, graph f A B ∧ ∀ x y, val f x y ↔ A x ∧ y = c :=
  makeGraph H ha (fun _ y => y = c)
    (ex (both (pairF 1 2 0) (.eq 0 3))) (fun _ => c)
    (by intros; simp only [exS,andS,pairS,sat,push])
    (fun _ _ _ e => e.symm ▸ hc) (fun _ _ => ⟨c,fun _ => Iff.rfl⟩)

theorem firstStrict (H : ZF V) {w a L C E Q z o : V} (hw : omega w)
    (T : tower w a L C E Q) (lad : ladder w a L) (ha : ord a)
    (hz : void z) (ho : succ z o) (h : le o a) :
    ¬ emb (row Q o) (row Q z) := by
  have zo := (ho z).mpr (.inr rfl)
  have za : le z a := .inl (subOfLe ha h z zo)
  have oz : ¬ void o := fun k => k z zo
  have mk (b : V) (hb : void b ∨ ∃ x, void x ∧ succ x b) :
      ∃ x, row C z x ∧ ∀ i y, val x i y ↔ i ∈ w ∧ y = b := by
    obtain ⟨x,g,e⟩ := constantGraph (B := fun b => void b ∨ ∃ x, void x ∧ succ x b)
      H (A := el w) ⟨w,fun _ => Iff.rfl⟩ hb
    exact ⟨x,((T.2.2.2 z za).1 x).mpr (.inl ⟨hz,g⟩),e⟩
  obtain ⟨x,hx,ex⟩ := mk z (.inl hz)
  obtain ⟨y,hy,ey⟩ := mk o (.inr ⟨z,hz,ho⟩)
  obtain ⟨u,gu,eu⟩ := constantGraph H (A := el w) ⟨w,fun _ => Iff.rfl⟩ hx
  obtain ⟨v,gv,ev⟩ := constantGraph H (A := el w) ⟨w,fun _ => Iff.rfl⟩ hy
  have hu := ((T.2.2.2 o h).1 u).mpr (.inr (.inl ⟨z,ho,gu⟩))
  have hv := ((T.2.2.2 o h).1 v).mpr (.inr (.inl ⟨z,ho,gv⟩))
  obtain ⟨q,gq,_,k,_⟩ := quotientMap H T lad ha h oz
  obtain ⟨m,um⟩ := total gq hu
  obtain ⟨n,vn⟩ := total gq hv
  rintro ⟨f,gf,i⟩
  obtain ⟨s,ms⟩ := total gf (typed gq um).2
  obtain ⟨t,nt⟩ := total gf (typed gq vn).2
  have r := zeroRow H T za hz
  have st := ((r s).mp (typed gf ms).2).trans ((r t).mp (typed gf nt).2).symm
  subst t
  have mn := i m n s ms nt
  subst n
  have uv := (k u v hu hv).mp ⟨m,um,vn⟩
  obtain ⟨j,wj,_⟩ := hw.1.1
  rcases ((relSame H T h).mp uv).2.2 with l|⟨b,hb,a',_⟩|l
  · exact oz l.1
  · have bz := succUniq H hb ho
    subst b
    obtain ⟨i',d,ld,rd⟩ := a' j x ((eu j x).mpr ⟨wj,rfl⟩)
    have dy := ((ev i' d).mp ld).2
    subst d
    rcases ((relSame H T za).mp rd).2.2 with l|⟨p,hp,_⟩|l
    · have xy := l.2
      subst y
      have e := ((ey j z).mp ((ex j z).mpr ⟨wj,rfl⟩)).2
      exact oz (e ▸ hz)
    · exact hz p ((hp p).mpr (.inr rfl))
    · exact l.1.1 hz
  · exact l.1.2 ⟨z,ho⟩
end IU4101
