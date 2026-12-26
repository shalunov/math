import IU4103Invariant
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}

variable {A : V}

def schedule (w a θ R Q l : V) := ∀ C t, ord t → ¬ void t → ∃ J B,
  pool Q a θ R C t J ∧ bank J t l θ w B ∧
  (∀ n U, val B n U → sub U θ ∧ small J t U) ∧
  ∀ T, exceptional Q a R T → small J t T →
    ∃ n, n ∈ w ∧ ∀ m U, sub n m → val B m U → sub T U

theorem makeSchedule (H : ZF V) (hw : omega w) (hr : rules R θ)
    (hc : countablyManyNoMaxTargets w Q a R) : ∃ l, schedule w a θ R Q l := by
  obtain ⟨l,_,_,k⟩ := finiteRunningUnions H hw hr hc
  refine ⟨l,?_⟩
  intro C t ot nz
  obtain ⟨J,B,p,g,e,s,_,h⟩ := k C t ot nz
  exact ⟨J,B,p,⟨g,e⟩,s,h⟩

def seqAt (e t b w r : V) := graph r (el w) (el t) ∧
  (∀ n y, val r n y ↔ n ∈ w ∧ cofinalAt e t b n y) ∧
  (∀ n y, val r n y → b ∈ y) ∧
  ∀ x, x ∈ t → ∃ n y, val r n y ∧ x ∈ y

/-- The earlier vector at stage n is uniquely identified by its index,
the fixed height listing, its enlarged cap list and the earlier table.
Only this definable relation is used for replacement. -/
theorem makeRows (H : ZF V) (hw : omega w) (oa : ord a) (ta : le t a)
    (lb : lastBase t b) (c : capList w θ a C) (p : prior w a θ R Q A t)
    (s : seqAt e t b w r) (gB : fam B (el w))
    (ok : ∀ n U, val B n U → sub U θ) :
    ∃ W, rows w a θ A t C b e B W := by
  refine makeGraph (A:=el w) (B:=fun _ => True) H ⟨w,fun _ => Iff.rfl⟩
    (stageRow w a θ A t C b e B)
    (ex (both (pairF 1 2 0) (stageRowF 3 4 5 6 7 8 9 10 11 2 0)))
    (push w (push a (push θ (push A (push t (push C (push b (push e (fun _ => B)))))))))
    (by intros; simp only [exS,andS,pairS,stageRowS,push]) (fun _ _ _ _ => trivial) ?_
  intro n nw
  obtain ⟨U,nU⟩ := total gB nw
  obtain ⟨y,ny⟩ := total s.1 nw
  have yt := (typed s.1 ny).2
  have ba : le b a := .inl (subOfLe oa ta _ lb.1)
  obtain ⟨D,d,add⟩ := nextCaps H hw c (ok n U nU) ba
  obtain ⟨j,_,un⟩ := p y yt D d
  refine ⟨j,fun f => ⟨?_,fun eq =>
    ⟨U,y,D,nU,((s.2.1 n y).mp ny).2,yt,d,add,(un f).mpr eq⟩⟩⟩
  rintro ⟨X,z,E,nX,cz,_,k,add',entry'⟩
  have xu := unique gB nX nU
  have zy := unique s.1 ((s.2.1 _ _).mpr ⟨nw,cz⟩) ny
  subst X z
  have ed := capUnique H k d add' add
  subst E
  exact (un f).mp entry'

theorem rowsSpec (p : prior w a θ R Q A t) (s : seqAt e t b w r)
    (h : rows w a θ A t C b e B W) (nf : val W n f) :
    ∃ U y D, val B n U ∧ val r n y ∧ capList w θ a D ∧ adds C D U b ∧
      solved Q a θ R D y f := by
  obtain ⟨nw,U,y,D,bn,m,yt,c,d,k⟩ := (h.2 _ _).mp nf
  exact ⟨U,y,D,bn,(s.2.1 _ _).mpr ⟨nw,m⟩,c,d,priorSolved p yt c k⟩

theorem rowsGood (ot : ord t) (p : prior w a θ R Q A t) (s : seqAt e t b w r)
    (h : rows w a θ A t C b e B W) (nf : val W n f) : competing Q a θ R C t f := by
  obtain ⟨_,y,_,_,ny,_,d,k⟩ := rowsSpec p s h nf
  exact ⟨k.1.1, fun i z hi iz => subTrans (k.1.2.1 i z hi iz) (ot.1 y (typed s.1 ny).2),
    fun X c v => k.1.2.2 X c ((d X c).mpr (.inl v))⟩

theorem rowsCap (p : prior w a θ R Q A t) (s : seqAt e t b w r)
    (h : rows w a θ A t C b e B W) (g : fam B (el w))
    (nU : val B n U) (nf : val W n f) : boundedOn f U b := by
  obtain ⟨X,_,_,nX,_,_,d,k⟩ := rowsSpec p s h nf
  have eq := unique g nX nU
  subst X
  exact k.1.2.2 U b ((d _ _).mpr (.inr ⟨rfl,rfl⟩))

theorem rowsCofinal (p : prior w a θ R Q A t) (s : seqAt e t b w r)
    (h : rows w a θ A t C b e B W)
    (sm : ∀ n U, val B n U → sub U θ ∧ small J t U)
    (x : V) (xt : x ∈ t) :
    ∃ n f y D X, val W n f ∧ x ∈ y ∧ b ∈ y ∧ y ∈ t ∧ adds C D X b ∧ small J t X ∧
      solved Q a θ R D y f := by
  obtain ⟨n,y,ny,xy⟩ := s.2.2.2 _ xt
  obtain ⟨f,nf⟩ := total h.1 (typed s.1 ny).1
  obtain ⟨X,z,D,nX,nz,_,d,k⟩ := rowsSpec p s h nf
  have eq := unique s.1 nz ny
  subst z
  exact ⟨n,f,y,D,X,nf,xy,s.2.2.1 _ _ ny,(typed s.1 ny).2,d,(sm n X nX).2,k⟩
end IU4103
