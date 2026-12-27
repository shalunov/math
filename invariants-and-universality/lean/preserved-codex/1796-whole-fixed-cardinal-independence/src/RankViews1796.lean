import RowExpansion1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {n E Y L J Z F r b t c y : M.obj}

structure View (M : ZFCModel.{0}) (n E Y L J F t c r b y : M.obj) : Prop where
  face : M.atPair E r b
  mark : M.mem y Y
  value : M.app F (M.ordered (M.ordered r b) y) = M.ordered t c
  row : M.Map t (M.succ n) M.K
  weight : M.mem c M.omegaOne
  last : M.app t n = M.app J (M.ordered r b)
  copy : ∀ i, M.mem i n → M.app t i = M.app (M.app L y) (M.app r i)

theorem Expanded.decode (a : Expanded M n E Y L J Z F)
    (h : Ranked M M.K M.omegaOne n E) (w : M.atPair Z t c) :
    ∃ r b y, View M n E Y L J F t c r b y := by
  obtain ⟨e,y,he,hy,e1⟩ := (a.range _).mp w
  obtain ⟨r,b,rfl,_⟩ := h.2.1 _ he
  obtain ⟨t',c',e2,m,hc,_,_,l,x⟩ := a.read _ _ _ he hy
  obtain ⟨rfl,rfl⟩ := ordered_inj (e1.symm.trans e2)
  exact ⟨_,_,_,he,hy,e1,m,hc,l,x⟩

theorem View.injective (a : View M n E Y L J F t c r b y)
    (h : Ranked M M.K M.omegaOne n E) (d : Copies M E Y L J) :
    M.InjOn t (M.succ n) := by
  obtain ⟨m,u⟩ := (h.row a.face).1
  have sep (i) (hi : M.mem i n) : M.app t i ≠ M.app t n := by
    rw [a.copy i hi,a.last]
    exact d.separate _ _ _ a.mark (m.2 _ hi).1 a.face
  intro i j hi hj eq
  rcases (M.mem_succ _ _).mp hi with e|rfl <;> rcases (M.mem_succ _ _).mp hj with f|rfl
  · rw [a.copy _ e,a.copy _ f] at eq
    exact u _ _ e f (d.unique _ _ _ _ a.mark a.mark (m.2 _ e).1 (m.2 _ f).1 eq).2
  · exact (sep i e eq).elim
  · exact (sep j f eq.symm).elim
  · rfl

theorem View.point (a : View M n E Y L J F t c r b y) (h : Ranked M M.K M.omegaOne n E)
    {x : M.obj} (u : ∃ i, M.atPair t i x) :
    x = M.app J (M.ordered r b) ∨
      ∃ v, M.mem v M.K ∧ (∃ i, M.atPair r i v) ∧ x = M.app (M.app L y) v := by
  obtain ⟨i,hi⟩ := u
  have e := (map_at a.row hi).symm
  rcases (M.mem_succ _ _).mp (pair_domain a.row hi).1 with l|rfl
  · have w := (h.row a.face).1.1.2 i l
    exact .inr ⟨_,w.1,⟨_,w.2⟩,e.trans (a.copy _ l)⟩
  exact .inl (e.trans a.last)

theorem View.shared {u v s l z x : M.obj}
    (a : View M n E Y L J F t c r b y) (a' : View M n E Y L J F u v s l z)
    (h : Ranked M M.K M.omegaOne n E) (d : Copies M E Y L J)
    (w : ∃ i, M.atPair t i x) (w' : ∃ i, M.atPair u i x) :
    ((r = s ∧ b = l) ∧ x = M.app J (M.ordered r b)) ∨
      (y = z ∧ ∃ p, (∃ i, M.atPair r i p) ∧ (∃ i, M.atPair s i p) ∧ x = M.app (M.app L y) p) := by
  rcases a.point h w with e|⟨p,hp,g,e⟩ <;> rcases a'.point h w' with q|⟨k,hk,o,q⟩
  · exact .inl ⟨ordered_inj (d.last_inj _ _ a.face a'.face (e.symm.trans q)),e⟩
  · exact (d.separate _ _ _ a'.mark hk a.face (q.symm.trans e)).elim
  · exact (d.separate _ _ _ a.mark hp a'.face (e.symm.trans q)).elim
  obtain ⟨f,rfl⟩ := d.unique _ _ _ _ a.mark a'.mark hp hk (e.symm.trans q)
  exact .inr ⟨f,_,g,o,e⟩

end IU1796.Lower
