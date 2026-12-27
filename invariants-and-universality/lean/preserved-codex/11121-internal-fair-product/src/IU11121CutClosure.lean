import IU11121GenuineProduct
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D E F K M L : N V} {l h o z : V.obj}

theorem dCut (V : ZFCModel.{0}) (i : Nat) : V.D (fun z => Cut V.toSets (z i)) := by
  unfold Cut
  repeat' first | apply dRat | apply dLt | apply D.atom | apply D.both | apply D.neg | apply D.imp |
    apply D.some | apply D.every

theorem dPlusWitness (V : ZFCModel.{0}) (i j k : Nat) :
    V.D (fun z => PlusWitness V (z i) (z j) (z k)) := by
  unfold PlusWitness RatSum RatLT Ratio
  cellCode V <;> exact 0

theorem zero_cut (V : ZFCModel.{0}) : Cut V.toSets V.empty :=
  ⟨⟨_,positive N.one_pos N.one_pos,V.laws.empty_spec _⟩,fun q h => (V.laws.empty_spec q h).elim,
    fun _ r _ h => (V.laws.empty_spec r h).elim⟩

theorem cut_bound (pr : V.Product V.omega V.omega p) (cx : Cut V.toSets x) : V.mem x (V.power p) := by
  apply (V.laws.power_spec _ _).mpr
  intro q h
  obtain ⟨a,b,⟨an,bn,_,e⟩,_⟩ := (cx.2.1 _ h).1
  exact (pr _).mpr ⟨_,_,an,bn,e⟩

theorem lt_pos (pr : PosRat V.toSets r) (lt : RatLT V.toSets r t) : PosRat V.toSets t := by
  obtain ⟨a,b,_,_,rfl⟩ := read_pos pr
  obtain ⟨_,_,c,d,_,_,h,g,k,l,m⟩ := lt
  obtain ⟨rfl,rfl⟩ := decompose h
  let i : N V := ⟨c,g.1⟩
  let j : N V := ⟨d,g.2.1⟩
  have h1 := (mul_iff (A := a) (B := j)).mp k
  have h2 := (mul_iff (A := i) (B := b)).mp l
  rw [h1,h2] at m
  have up := (N.nonneg _).trans_lt (show a*j < i*b from N.lt.mpr m)
  refine ⟨c,d,g,?_⟩
  intro e
  rw [show i = (0 : N V) from N.ext (a := i) e,zero_mul] at up
  exact (lt_irrefl _ up)

theorem plus_set (V : ZFCModel.{0}) (x y : V.obj) :
    ∃ t, ∀ q, V.mem q t ↔ PosRat V.toSets q ∧ PlusWitness V x y q := by
  obtain ⟨p,hp⟩ := V.cartesian V.omega V.omega
  obtain ⟨t,h⟩ := V.cut p (push x (V.env y))
    (fun z => PosRat V.toSets (z 0) ∧ PlusWitness V (z 1) (z 2) (z 0))
    ((dRat V 0).both (dPlusWitness V 1 2 0))
  refine ⟨t,fun q => (h q).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨⟨a,b,⟨ha,hb,_,e⟩,_⟩,_⟩
  exact (hp _).mpr ⟨a,b,ha,hb,e⟩

theorem plus_cut (cx : Cut V.toSets x) (cy : Cut V.toSets y)
    (h : ∀ q, V.mem q t ↔ PosRat V.toSets q ∧ PlusWitness V x y q) : Cut V.toSets t := by
  let n := idx V x 1+idx V y 1+2
  refine ⟨⟨frac (n+1) 1,positive (next_pos n) N.one_pos,?_⟩,?_,?_⟩
  · intro m
    have bad : (n+1)*1 < n*1 := witness_bound cx cy N.one_pos N.one_pos ((h _).mp m).2
    rw [mul_one,mul_one] at bad
    exact bad.not_ge (plus_incr _ N.one_pos).le
  · intro q m
    obtain ⟨pq,p,r,w,e,f,u,l⟩ := (h _).mp m
    obtain ⟨s,ps,qs,sw⟩ := rate_between pq (lt_pos pq l) l
    exact ⟨pq,s,(h _).mpr ⟨ps,p,r,w,e,f,u,sw⟩,qs⟩
  · intro q r pq m l
    obtain ⟨pr,p,s,w,e,f,u,k⟩ := (h _).mp m
    exact (h _).mpr ⟨pq,p,s,w,e,f,u,rate_trans pq pr (lt_pos pr k) l k⟩

theorem add_exists (cx : Cut V.toSets x) (cy : Cut V.toSets y) :
    ∃ t, Cut V.toSets t ∧ Add V.toSets x y t := by
  by_cases hx : x = V.empty
  · exact ⟨y,cy,.inl ⟨hx,rfl⟩⟩
  by_cases hy : y = V.empty
  · exact ⟨x,cx,.inr (.inl ⟨hy,rfl⟩)⟩
  obtain ⟨t,h⟩ := plus_set V x y
  refine ⟨t,plus_cut cx cy h,.inr (.inr ⟨hx,hy,?_,h⟩)⟩
  obtain ⟨q,m⟩ := inhabited_of_ne (V := V) hx
  obtain ⟨pq,r,mr,lt⟩ := cx.2.1 q m
  obtain ⟨a,b,_,bp,rfl⟩ := read_pos (cx.2.1 _ mr).1
  have s : RatSum V.toSets (frac a b) (frac 0 1) (frac a b) := by
    rw [frac_sum bp N.one_pos,mul_one,mul_one,zero_mul,add_zero]
  have mt := (h _).mpr ⟨pq,_,_,_,.inl mr,.inr rfl,s,lt⟩
  exact fun e => V.laws.empty_spec _ (e ▸ mt)

theorem add_mono (cx : Cut V.toSets x) (cy : Cut V.toSets y) (cz : Cut V.toSets z)
    (cu : Cut V.toSets u) (cv : Cut V.toSets v) (cw : Cut V.toSets w)
    (s : Add V.toSets x y z) (r : Add V.toSets u v w) (xu : V.sub x u) (yv : V.sub y v) :
    V.sub z w := by
  apply reflect_sub cz cw (1+2)
  intro m hm
  have h := (sum_grid cx cy cz s hm).2
  have l := (add_le_add (idx_mono cx cu hm xu) (idx_mono cy cv hm yv)).trans (sum_grid cu cv cw r hm).1
  rw [← add_assoc]
  exact h.trans (add_le_add_left l _)

end
end IU11121.ProductSpace

