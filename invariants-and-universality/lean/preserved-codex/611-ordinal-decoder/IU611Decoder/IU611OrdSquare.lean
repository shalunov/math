import IU611TruthUnique
import IU611NativeOrdinalBind

/-! A uniform max-then-lex well-order on pairs of arbitrary internal ordinals.
The earlier countable pairing takes values below ω₁. Here no ordinal is excluded. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable [z : ZF M] {a b c d e f g h i j k l m n p q r s t v w x y : M.obj}

def Peak (M : Sets.{u}) (x m i j : M.obj) :=
  x = M.ordered i j ∧ M.Ordinal i ∧ M.Ordinal j ∧
    M.sub i m ∧ M.sub j m ∧ (m = i ∨ m = j)

def Prior (M : Sets.{u}) (x y : M.obj) :=
  ∃ m i j n k l, Peak M x m i j ∧ Peak M y n k l ∧ Lt3 M m i j n k l

def Box (M : Sets.{u}) (d b : M.obj) :=
  ∀ x, M.mem x b ↔ ∃ m i j, Peak M x m i j ∧ M.mem m d

theorem D.peak {x m i j : α → M.obj} (hx : E.V x) (hm : E.V m)
    (hi : E.V i) (hj : E.V j) : D E (fun t => Peak M (x t) (m t) (i t) (j t)) := by
  unfold Peak; fo

theorem D.prior {x y : α → M.obj} (hx : E.V x) (hy : E.V y) :
    D E (fun t => Prior M (x t) (y t)) := by
  unfold Prior Lt3
  repeat' first | apply D.peak | foStep

theorem D.box {d b : α → M.obj} (hd : E.V d) (hb : E.V b) :
    D E (fun t => Box M (d t) (b t)) := by
  unfold Box
  repeat' first | apply D.peak | foStep

theorem peakExists (hi : M.Ordinal i) (hj : M.Ordinal j) :
    ∃ m, Peak M (M.ordered i j) m i j := by
  rcases compareSub hi hj with k|k
  · exact ⟨j,rfl,hi,hj,k,subRefl _,.inr rfl⟩
  exact ⟨i,rfl,hi,hj,subRefl _,k,.inl rfl⟩

omit z in
theorem Peak.ord (h : Peak M x m i j) : M.Ordinal m :=
  h.2.2.2.2.2.elim (fun e => e.symm ▸ h.2.1) (fun e => e.symm ▸ h.2.2.1)

theorem Peak.unique (h : Peak M x m i j) (g : Peak M x n k l) :
    m = n ∧ i = k ∧ j = l := by
  obtain ⟨rfl,rfl⟩ := orderedEq.mp (h.1.symm.trans g.1)
  have w {a b} (u : Peak M x a i j) (v : Peak M x b i j) : M.sub a b := by
    rcases u.2.2.2.2.2 with rfl|rfl
    · exact v.2.2.2.1
    exact v.2.2.2.2.1
  exact ⟨subExt (w h g) (w g h),rfl,rfl⟩

theorem boxExists (hd : M.Ordinal d) : ∃ b, Box M d b := by
  obtain ⟨b,hb⟩ := productExists d d
  refine ⟨_,fun x => (hb x).trans ?_⟩
  constructor
  · rintro ⟨i,j,hi,hj,rfl⟩
    obtain ⟨m,k⟩ := peakExists (memberOrd hd hi) (memberOrd hd hj)
    refine ⟨_,_,_,k,?_⟩
    rcases k.2.2.2.2.2 with rfl|rfl <;> assumption
  rintro ⟨m,i,j,h,hm⟩
  have u {v} (hv : M.Ordinal v) (s : M.sub v m) : M.mem v d :=
    (ordinalSub hv.1 h.ord s).elim (fun e => e.symm ▸ hm) (hd.1 _ hm _)
  exact ⟨_,_,u h.2.1 h.2.2.2.1,u h.2.2.1 h.2.2.2.2.1,h.1⟩

theorem Peak.rel (h : Peak M x m i j) (g : Peak M y n k l) :
    Prior M x y ↔ Lt3 M m i j n k l := by
  refine ⟨?_,fun p => ⟨_,_,_,_,_,_,h,g,p⟩⟩
  rintro ⟨_,_,_,_,_,_,u,v,w⟩
  obtain ⟨rfl,rfl,rfl⟩ := h.unique u
  obtain ⟨rfl,rfl,rfl⟩ := g.unique v
  exact w

theorem Peak.compare (h : Peak M x m i j) (g : Peak M y n k l) :
    x = y ∨ Prior M x y ∨ Prior M y x := by
  rw [h.rel g,g.rel h]
  rcases ordinalCompare h.ord g.ord with rfl|p|p
  · rcases ordinalCompare h.2.1 g.2.1 with rfl|p|p
    · rcases ordinalCompare h.2.2.1 g.2.2.1 with rfl|p|p
      · exact .inl (h.1.trans g.1.symm)
      · exact .inr (.inl (.inr ⟨rfl,.inr ⟨rfl,p⟩⟩))
      exact .inr (.inr (.inr ⟨rfl,.inr ⟨rfl,p⟩⟩))
    · exact .inr (.inl (.inr ⟨rfl,.inl p⟩))
    exact .inr (.inr (.inr ⟨rfl,.inl p⟩))
  · exact .inr (.inl (.inl p))
  exact .inr (.inr (.inl p))

theorem priorTrans (h : Prior M x y) (g : Prior M y t) : Prior M x t := by
  obtain ⟨m,i,j,n,k,l,u,v,h⟩ := h
  obtain ⟨_,_,_,a,b,c,w,q,g⟩ := g
  obtain ⟨rfl,rfl,rfl⟩ := v.unique w
  apply (u.rel q).mpr
  rcases h with h|⟨rfl,h⟩ <;> rcases g with g|⟨rfl,g⟩
  · exact .inl (q.ord.1 _ g _ h)
  · exact .inl h
  · exact .inl g
  refine .inr ⟨rfl,?_⟩
  rcases h with h|⟨rfl,h⟩ <;> rcases g with g|⟨rfl,g⟩
  · exact .inl (q.2.1.1 _ g _ h)
  · exact .inl h
  · exact .inl g
  exact .inr ⟨rfl,q.2.2.1.1 _ g _ h⟩

theorem Box.down (h : Box M d b) (hd : M.Ordinal d) (hy : M.mem y b)
    (e : Prior M x y) : M.mem x b := by
  obtain ⟨m,i,j,n,k,l,u,v,w⟩ := e
  obtain ⟨_,_,_,q,g⟩ := (h _).mp hy
  obtain ⟨rfl,rfl,rfl⟩ := v.unique q
  refine (h _).mpr ⟨_,_,_,u,?_⟩
  rcases w with l|⟨rfl,_⟩
  · exact hd.1 _ g _ l
  exact g

theorem Box.first (h : Box M d b) (hs : M.sub s b) (ne : s ≠ M.empty) :
    ∃ x, M.mem x s ∧ ∀ y, M.mem y s → ¬ Prior M y x := by
  obtain ⟨x,hx,_⟩ := z.foundation s ne
  obtain ⟨m,i,j,u,_⟩ := (h _).mp (hs _ hx)
  let P := fun m => ∃ i j x, M.mem x s ∧ Peak M x m i j
  let Q := fun m i => ∃ j x, M.mem x s ∧ Peak M x m i j
  let R := fun m i j => ∃ x, M.mem x s ∧ Peak M x m i j
  obtain ⟨a,_,⟨i',j',y,hy,v⟩,ma⟩ := leastOrd (P:=P)
    (by unfold P;repeat' first | apply D.peak | foStep) ⟨_,u.ord,_,_,_,hx,u⟩
  obtain ⟨c,_,⟨j'',w,hw,l⟩,mc⟩ := leastOrd (P:=Q a)
    (by unfold Q;repeat' first | apply D.peak | foStep) ⟨_,v.2.1,_,_,hy,v⟩
  obtain ⟨e,_,⟨t,ht,q⟩,me⟩ := leastOrd (P:=R a c)
    (by unfold R;repeat' first | apply D.peak | foStep) ⟨_,l.2.2.1,_,hw,l⟩
  refine ⟨_,ht,fun v hv p => ?_⟩
  obtain ⟨n,k,j,g,_⟩ := (h _).mp (hs _ hv)
  rcases (g.rel q).mp p with p|⟨rfl,p|⟨rfl,p⟩⟩
  · exact ma _ p ⟨_,_,_,hv,g⟩
  · exact mc _ p ⟨_,_,hv,g⟩
  exact me _ p ⟨_,hv,g⟩

end IU611.L
