import IU845Play
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w σ x y z i j k : M}

theorem Strategy.agree {b : Prop} (s : Strategy w σ b) (Z : ZF M) (hw : Omega w)
    {x' y' : M} (xy : At σ x y) (xy' : At σ x' y') (iw : i ∈ₘ w)
    (h : Agree i x x') : Agree i y y' := by
  intro t ti
  exact s.2 x x' y y' t xy xy' (Z.transOmega hw i iw t ti)
    (fun l lt => h l (Z.natTrans hw i iw t ti l lt)) (.inr (h t ti))

def Double (σ x i v : M) := ∃ y z, At σ x y ∧ At σ y z ∧ At z i v

theorem Strategy.doubleEq {b : Prop} (s : Strategy w σ b)
    {v : M} (xy : At σ x y) (yz : At σ y z) (d : Double σ x i v) : At z i v := by
  obtain ⟨a,c,h,e,t⟩ := d
  rw [s.1.uniq h xy] at e
  exact s.1.uniq e yz ▸ t

theorem Strategy.twice {b : Prop} (s : Strategy w σ b)
    (px : Plays w x) : ∃ y z, At σ x y ∧ At σ y z := by
  obtain ⟨a,xa⟩ := s.1.get px
  obtain ⟨c,ac⟩ := s.1.get (s.1.pair xa).2
  exact ⟨a,c,xa,ac⟩

/-- For player I the double response at the next round is already
fixed by the opponent's strict past. -/
theorem Strategy.firstLoop (s : Strategy w σ True) (Z : ZF M) (hw : Omega w) :
    ∃ x y z, At σ x y ∧ At σ y z ∧
      ∀ i j v, Succ i j → At z j v → At x i v := by
  let R (i x v : M) := ∃ j, Succ i j ∧ Double σ x j v
  have d : D (fun v : Fin 3 → M => R (v 0) (v 1) (v 2)) := by
    unfold R Succ Double
    by_formula
  have tot : ∀ i, i ∈ₘ w → ∀ x, Plays w x → ∃! v, v ∈ₘ w ∧ R i x v := by
    intro i iw x px
    obtain ⟨a,b,xa,ab⟩ := s.twice px
    obtain ⟨j,t,jw⟩ := hw.1.2 i iw
    have pb := (s.1.pair ab).2
    obtain ⟨v,bv⟩ := Graph.get pb jw
    refine ⟨v,⟨(Graph.pair pb bv).2,j,t,a,b,xa,ab,bv⟩,?_⟩
    rintro m ⟨_,l,h,db⟩
    rw [Z.succEq h t] at db
    exact Graph.uniq pb (s.doubleEq xa ab db) bv
  have caus : ∀ i x a m, i ∈ₘ w → Plays w x → Plays w a →
      Agree i x a → R i x m → R i a m := by
    rintro i x a m iw _ pa ag ⟨j,t,y,z,xy,yz,zm⟩
    obtain ⟨b,c,ab,bc⟩ := s.twice pa
    have h : Agree j y b := by
      intro k kj
      rcases (t k).mp kj with ki|rfl
      · exact s.agree Z hw xy ab iw ag k ki
      · exact s.2 x a y b _ xy ab iw ag (.inl trivial)
    exact ⟨j,t,b,c,ab,bc,(s.2 y b z c j yz bc (Z.succMem hw t iw) h (.inl trivial) m).mp zm⟩
  obtain ⟨x,px,eq⟩ := Z.causal hw R d tot caus
  obtain ⟨y,z,xy,yz⟩ := s.twice px
  refine ⟨x,y,z,xy,yz,?_⟩
  intro i j v t zv
  have pz := (s.1.pair yz).2
  have iw := Z.transOmega hw j (Graph.pair pz zv).1 i ((t i).mpr (.inr rfl))
  obtain ⟨m,xm⟩ := Graph.get px iw
  obtain ⟨l,h,db⟩ := eq i m xm
  rw [Z.succEq h t] at db
  exact Graph.uniq pz (s.doubleEq xy yz db) zv ▸ xm

def Larger (a b v : M) := (a ∈ₘ b ∧ v = b) ∨ (¬ a ∈ₘ b ∧ v = a)

theorem largerUnique {a b v t : M} (h : Larger a b v) (e : Larger a b t) : v = t := by
  rcases h with ⟨l,rfl⟩|⟨l,rfl⟩ <;> rcases e with ⟨r,rfl⟩|⟨r,rfl⟩
  · rfl
  · exact (r l).elim
  · exact (l r).elim
  · rfl

def SecondStep (σ i x v : M) := (EmptySet i ∧ v = i) ∨
  ∃ j b, Succ j i ∧ Double σ x j b ∧ Larger i b v

theorem Strategy.secondLoop (s : Strategy w σ False) (Z : ZF M) (hw : Omega w) :
    ∃ x y z, At σ x y ∧ At σ y z ∧
      (∀ i v, At x i v → Sub i v) ∧
      ∀ i j b v, Succ i j → At z i b → At x j v → Sub b v := by
  have d : D (fun v : Fin 3 → M => SecondStep σ (v 0) (v 1) (v 2)) := by
    unfold SecondStep Succ Double Larger EmptySet
    by_formula
  have tot : ∀ i, i ∈ₘ w → ∀ x, Plays w x → ∃! v, v ∈ₘ w ∧ SecondStep σ i x v := by
    intro i iw x px
    rcases Z.prev hw i iw with e|⟨j,jw,t⟩
    · refine ⟨i,⟨iw,.inl ⟨e,rfl⟩⟩,?_⟩
      rintro v ⟨_,⟨_,rfl⟩|⟨j,_,h,_⟩⟩
      · rfl
      · exact (e j ((h j).mpr (.inr rfl))).elim
    obtain ⟨y,z,xy,yz⟩ := s.twice px
    have pz := (s.1.pair yz).2
    obtain ⟨b,zb⟩ := Graph.get pz jw
    have ex : ∃ v, v ∈ₘ w ∧ Larger i b v := by
      by_cases h : i ∈ₘ b
      · exact ⟨b,(Graph.pair pz zb).2,.inl ⟨h,rfl⟩⟩
      · exact ⟨i,iw,.inr ⟨h,rfl⟩⟩
    obtain ⟨v,vw,la⟩ := ex
    refine ⟨v,⟨vw,.inr ⟨j,b,t,⟨y,z,xy,yz,zb⟩,la⟩⟩,?_⟩
    rintro m ⟨_,⟨e,_⟩|⟨l,c,h,db,lc⟩⟩
    · exact (e j ((t j).mpr (.inr rfl))).elim
    rw [Z.succInj h t] at db
    rw [Graph.uniq pz (s.doubleEq xy yz db) zb] at lc
    exact largerUnique lc la
  have caus : ∀ i x a m, i ∈ₘ w → Plays w x → Plays w a →
      Agree i x a → SecondStep σ i x m → SecondStep σ i a m := by
    rintro i x a m iw _ pa ag (e|⟨j,b,t,⟨y,z,xy,yz,zb⟩,la⟩)
    · exact .inl e
    obtain ⟨c,r,ac,cr⟩ := s.twice pa
    have e := s.agree Z hw xy ac iw ag
    have h := s.agree Z hw yz cr iw e
    exact .inr ⟨j,b,t,⟨c,r,ac,cr,(h j ((t j).mpr (.inr rfl)) b).mp zb⟩,la⟩
  obtain ⟨x,px,eq⟩ := Z.causal hw (SecondStep σ) d tot caus
  obtain ⟨y,z,xy,yz⟩ := s.twice px
  refine ⟨x,y,z,xy,yz,?_,?_⟩
  · intro i v xv
    rcases eq i v xv with ⟨_,rfl⟩|⟨j,b,_,db,⟨ib,rfl⟩|⟨_,rfl⟩⟩
    · exact fun _ h => h
    · exact Z.natTrans hw v (Graph.pair (s.1.pair yz).2 (s.doubleEq xy yz db)).2 i ib
    · exact fun _ h => h
  · intro i j b v t zb xv
    rcases eq j v xv with ⟨e,_⟩|⟨l,c,h,db,lc⟩
    · exact (e i ((t i).mpr (.inr rfl))).elim
    have pz := (s.1.pair yz).2
    rw [Z.succInj h t] at db
    rw [Graph.uniq pz (s.doubleEq xy yz db) zb] at lc
    rcases lc with ⟨_,rfl⟩|⟨n,rfl⟩
    · exact fun _ a => a
    have jw := (Graph.pair px xv).1
    rcases Z.compareNat hw v jw b (Graph.pair pz zb).2 with rfl|jb|bj
    · exact fun _ a => a
    · exact (n jb).elim
    · exact Z.natTrans hw v jw b bj
end IU845
