import RowTools1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {n E Y L J Z F : M.obj}

structure Expanded (M : ZFCModel.{0}) (n E Y L J Z F : M.obj) : Prop where
  small : Below M Z
  range : ∀ w, M.mem w Z ↔ ∃ e y, M.mem e E ∧ M.mem y Y ∧ M.app F (M.ordered e y) = w
  read : ∀ r b y, M.atPair E r b → M.mem y Y → ∃ t c,
    M.app F (M.ordered (M.ordered r b) y) = M.ordered t c ∧
    M.Map t (M.succ n) M.K ∧ M.mem c M.omegaOne ∧
    (b = c ∨ M.mem b c) ∧
    (M.app y (M.ordered r b) = c ∨ M.mem (M.app y (M.ordered r b)) c) ∧
    M.app t n = M.app J (M.ordered r b) ∧
    ∀ i, M.mem i n → M.app t i = M.app (M.app L y) (M.app r i)

theorem expansion (h : Ranked M M.K M.omegaOne n E) (w : Below M Y)
    (yset : Dominates M E Y) (d : Copies M E Y L J) :
    ∃ Z F, Expanded M n E Y L J Z F := by
  obtain ⟨C,c⟩ := M.cartesian E Y
  obtain ⟨W,a⟩ := M.map_space (M.succ n) M.K
  obtain ⟨B,p⟩ := M.cartesian W M.omegaOne
  obtain ⟨R,u⟩ := M.relate C B (push n (push L (M.env J)))
    (fun s => StepRow M (s 2) (s 3) (s 4) (s 0) (s 1)) (by apply step_formula)
  change M.Rel C B R (StepRow M n L J) at u
  obtain ⟨F,m,o⟩ := ZFCModel.select u (fun z hz => by
    obtain ⟨e,y,he,hy,rfl⟩ := (c _).mp hz
    obtain ⟨r,b,rfl,⟨v,_⟩,hb⟩ := h.2.1 _ he
    obtain ⟨g,k,q⟩ := precompose v (d.copy _ hy)
    obtain ⟨t,mt,et,ot⟩ := append_row k (d.last.2 _ he).1
    have j := (yset.1 y hy).2 _ he
    obtain ⟨l,hl,i,s⟩ := ord_max hb j.1
    refine ⟨_,prod_hit p ((a _).mpr mt) hl,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,
      j.2,i,s,d.entry _ hy,(d.last.2 _ he).2,?_,?_⟩
    · exact et ▸ (mt.2 n ((M.mem_succ _ _).mpr (.inr rfl))).2
    intro i x z w1 w2
    have hi := (pair_domain v w1).1
    have eq := (ot _ hi).trans (q _ hi)
    rw [map_at v w1,map_at (d.copy _ hy) w2] at eq
    exact eq ▸ (mt.2 _ ((M.mem_succ _ _).mpr (.inl hi))).2)
  obtain ⟨Z,bz,zz⟩ := range_map m
  refine ⟨Z,F,(((show Below M E from h.1).prod w c).mono bz),?_,?_⟩
  · intro z
    rw [zz]
    constructor
    · rintro ⟨x,hx,t⟩
      obtain ⟨e,y,he,hy,rfl⟩ := (c _).mp hx
      exact ⟨e,y,he,hy,t⟩
    · rintro ⟨e,y,he,hy,t⟩
      exact ⟨_,prod_hit c he hy,t⟩
  intro r b y he hy
  have hz := prod_hit c he hy
  obtain ⟨e,y',r',b',t,l,k,f,q,ez,ee,ew,j,i,s,t1,t2,t3,t4⟩ := o _ hz
  obtain ⟨rfl,rfl⟩ := ordered_inj ez
  obtain ⟨rfl,rfl⟩ := ordered_inj ee
  obtain ⟨T,D,hT,hD,ex⟩ := (p _).mp (m.2 _ hz).1
  obtain ⟨rfl,rfl⟩ := ordered_inj (ew.symm.trans ex)
  have mt := (a _).mp hT
  have mf := (h.row he).1.1
  rw [← map_at (yset.1 y hy) j] at s
  rw [← map_at d.last t2] at t3
  rw [← d.functional _ _ t1] at t4
  refine ⟨_,_,ew,mt,hD,i,s,map_at mt t3,?_⟩
  exact fun _ hi => map_at mt (t4 _ _ _ (mf.2 _ hi).2
    ((d.copy _ hy).2 _ (mf.2 _ hi).1).2)

end IU1796.Lower
