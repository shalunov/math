import IU4101Initial
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]
universe v
variable {U : Type v} [Membership U U]

/-- Agreement on the internally copied rows. The new model can have
additional codes at each height. -/
def Fits (C E D F j : V) :=
  (∀ x, row C j x → row D j x) ∧
  ∀ x y, row C j x → row C j y → (rel E j x y ↔ rel F j x y)
def fitsF (C E D F' j : Nat) :=
  both (.all (.imp (rowF (C+1) (j+1) 0) (rowF (D+1) (j+1) 0)))
    (.all (.all (.imp (rowF (C+2) (j+2) 1) (.imp (rowF (C+2) (j+2) 0)
      (iffF (relF (E+2) (j+2) 1 0) (relF (F'+2) (j+2) 1 0))))))
theorem fitsS (s : Nat → V) (C E D F' j : Nat) :
    sat (fitsF C E D F' j) s ↔ Fits (s C) (s E) (s D) (s F') (s j) := by
  simp only [fitsF,Fits,andS,iffS,rowS,relS,sat,push]

theorem fitStep (H : ZF V) {w L C E D F' Q a j : V}
    (lad : ladder w a L) (tw : tower w a L D F' Q) (ja : le j a)
    (codes : ∀ x, row C j x → code w L C j x)
    (eq : ∀ x y, row C j x → row C j y → (rel E j x y ↔ same L E j x y))
    (ih : ∀ k, k ∈ j → Fits C E D F' k) : Fits C E D F' j := by
  have small (k b : V) (m : rel L j k b) : b ∈ j := by
    obtain ⟨r,v,h⟩ := m
    rcases lad.2 j r v with u|u
    · exact (typed u.1 h).2
    · exact (typed u.1 h).2
  have code' (x : V) (h : row C j x) : row D j x := by
    apply ((tw.2.2.2 j ja).1 x).mpr
    rcases codes x h with z|⟨k,s,g⟩|⟨l,g,t⟩
    · exact .inl z
    · exact .inr (.inl ⟨k,s,retype g (fun _ y v =>
        (ih k ((s k).mpr (.inr rfl))).1 y (typed g v).2)⟩)
    · exact .inr (.inr ⟨l,g,fun k b y m n => (ih b (small k b m)).1 y (t k b y m n)⟩)
  refine ⟨code',?_⟩
  intro x y hx hy
  have d := code' x hx
  have f := code' y hy
  have rs : rel F' j x y ↔ same L F' j x y :=
    (relSame H tw ja).trans ⟨fun h => h.2.2,fun h => ⟨d,f,h⟩⟩
  refine (eq x y hx hy).trans (Iff.trans ?_ rs.symm)
  have g (k : V) (s : succ k j) (z : V) (hz : row C j z) : graph z (el w) (row C k) := by
    rcases codes z hz with a'|⟨b,t,u⟩|a'
    · exact (a'.1 k ((s k).mpr (.inr rfl))).elim
    · exact (succUniq H t s) ▸ u
    · exact (a'.1.2 ⟨k,s⟩).elim
  have hits (k : V) (s : succ k j) (u v : V) (m : row C j u) (n : row C j v) :
      hit E k u v ↔ hit F' k u v := by
    have q := (ih k ((s k).mpr (.inr rfl))).2
    constructor
    · intro h a' b p
      obtain ⟨r,t,l,o⟩ := h a' b p
      exact ⟨r,t,l,(q b t (typed (g k s u m) p).2 (typed (g k s v n) l).2).mp o⟩
    · intro h a' b p
      obtain ⟨r,t,l,o⟩ := h a' b p
      exact ⟨r,t,l,(q b t (typed (g k s u m) p).2 (typed (g k s v n) l).2).mpr o⟩
  have coord (l : lim j) (z : V) (hz : row C j z) (k b v : V)
      (a' : rel L j k b) (m : val z k v) : row C b v := by
    rcases codes z hz with h|⟨s,t,_⟩|h
    · exact (l.1 h.1).elim
    · exact (l.2 ⟨s,t⟩).elim
    · exact h.2.2 k b v a' m
  refine or_congr Iff.rfl (or_congr
    (exists_congr fun k => and_congr_right fun s =>
      and_congr (hits k s x y hx hy) (hits k s y x hy hx))
    (and_congr_right fun l => ?_))
  constructor
  · intro h k b u v m n o
    exact ((ih b (small k b m)).2 u v (coord l x hx k b u m n)
      (coord l y hy k b v m o)).mp (h k b u v m n o)
  · intro h k b u v m n o
    exact ((ih b (small k b m)).2 u v (coord l x hx k b u m n)
      (coord l y hy k b v m o)).mpr (h k b u v m n o)

/-- Internal separation in V can see the entire old code table i C.
No induction in the metatheory on the ordinals of either model. -/
theorem towerAbsolute (H : ZF V) (h : ZF U) {i : U → V} (J : Initial i)
    {w a L C E Q j : U} {D F' Q' : V}
    (inner : tower w a L C E Q) (outer : tower (i w) (i a) (i L) D F' Q')
    (lad : ladder (i w) (i a) (i L)) (ha : ord (i a)) (ja : le j a) :
    (∀ x, row C j x → row D (i j) (i x)) ∧
    ∀ x y, row C j x → row C j y → (rel F' (i j) (i x) (i y) ↔ rel E j x y) := by
  have step (b : V) (ba : le b (i a)) (prev : ∀ k, k ∈ b → Fits (i C) (i E) D F' k) :
      Fits (i C) (i E) D F' b := by
    have old : ∃ k, le k a ∧ i k = b := by
      rcases ba with e|e
      · obtain ⟨k,ka,t⟩ := (J.down a b).mp e
        exact ⟨k,.inl ka,t⟩
      · exact ⟨a,.inr rfl,e.symm⟩
    obtain ⟨k,ka,e⟩ := old
    subst b
    refine fitStep H lad outer ba ?_ ?_ prev
    · intro x hx
      obtain ⟨u,m,r⟩ := J.rowBack hx
      subst x
      exact J.codeUp (((inner.2.2.2 k ka).1 u).mp m)
    · intro x y hx hy
      obtain ⟨u,m,r⟩ := J.rowBack hx
      obtain ⟨v,n,t⟩ := J.rowBack hy
      subst x y
      exact (J.relAbs E k u v).trans ((relSame h inner ka).trans
        ⟨fun q => (J.sameAbs L E k u v).mpr q.2.2,
          fun q => ⟨m,n,(J.sameAbs L E k u v).mp q⟩⟩)
  obtain ⟨S,s⟩ := sep H (i a) (fun z => ¬ Fits (i C) (i E) D F' z)
    (.imp (fitsF 1 2 3 4 0) .bot) (push (i C) (push (i E) (push D fun _ => F')))
    (by intro; simp only [fitsS,sat,push,Not])
  have empty : void S := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨k,z,m⟩ := H.2.1 S ne
    obtain ⟨ka,bad⟩ := (s k).mp z
    exact bad (step k (.inl ka) fun r l => Classical.byContradiction fun e =>
      m r l ((s r).mpr ⟨ha.1 _ ka _ l,e⟩))
  have big : le (i j) (i a) := ja.elim (fun k => .inl ((J.mem _ _).mpr k))
    (fun k => .inr (congrArg i k))
  have f := step (i j) big (fun k l => Classical.byContradiction fun e =>
    empty k ((s k).mpr ⟨subOfLe ha big k l,e⟩))
  exact ⟨fun x m => f.1 _ ((J.rowAbs _ _ _).mpr m),fun x y m n =>
    (f.2 _ _ ((J.rowAbs _ _ _).mpr m) ((J.rowAbs _ _ _).mpr n)).symm.trans
      (J.relAbs _ _ _ _)⟩
end IU4101
