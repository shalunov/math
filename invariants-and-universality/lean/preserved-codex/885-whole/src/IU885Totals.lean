import IU885Weights
/-! Summation of approximations on arbitrary internal subfamilies of words. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

variable {Q p W ρ A B S J T D E x y v m n j U V : M} {d : Amount M}

theorem mass_add (h : RepresentativeLaw Q p W ρ) (a : Alphabet m n J)
    (s : Sub D J) (g : j ∈ₘ J) (r : ¬j ∈ₘ D) (b : Adds D j E)
    (i : Mass ρ m n A D x) (t : Weight ρ m n A j y) (e : Mass ρ m n A E v) :
    IU845.CutSum ωₘ x y v ∧ Sub x v ∧ Sub y v := by
  obtain ⟨P,X,f,l,u⟩ := i
  obtain ⟨R,Y,c,w,z⟩ := t
  obtain ⟨F,Z,o,q,k⟩ := e
  have un : IU845.Union X Y Z := by
    intro i
    change i ∈ₘ Z ↔ i ∈ₘ X ∨ i ∈ₘ Y
    rw [q,l,w]
    have m' : i ∈ₘ F ↔ i ∈ₘ P ∨ i ∈ₘ R := f.add o c b i
    rw [m']
    tauto
  have dis : IU845.Disjoint X Y := by
    intro i hx hy
    obtain ⟨_,t',d',u'⟩ := (f i).mp ((l _).mp hx).2
    have v' := ((c i).mp ((w _).mp hy).2).2
    have eq := a.unique (s _ d') g
      (fun m hm h' => (u' m hm h').trans (v' m hm h').symm)
    exact r (eq ▸ d')
  exact ⟨h.law.2.2.1 _ _ _ _ _ _ dis un u z k,h.law.mono (IU851.Join.host (model M)) (IU851.Join.sameOmega (model M)) u k (fun _ i => (un _).mpr (.inl i)),
    h.law.mono (IU851.Join.host (model M)) (IU851.Join.sameOmega (model M)) z k (fun _ i => (un _).mpr (.inr i))⟩

theorem Mass.unit (h : RepresentativeLaw Q p W ρ) (i : Mass ρ m n A D x) :
    IU845.UnitCut ωₘ x := by
  obtain ⟨_,_,_,_,e⟩ := i
  exact (h.law.1.pair e).2

theorem Weight.unit (h : RepresentativeLaw Q p W ρ) (i : Weight ρ m n A j x) :
    IU845.UnitCut ωₘ x := by
  obtain ⟨_,_,_,_,e⟩ := i
  exact (h.law.1.pair e).2

theorem Mass.full (h : RepresentativeLaw Q p W ρ) (a : Alphabet m n J) (i : edge ρ A x) :
    Mass ρ m n A J x :=
  ⟨_,_,a.full,fun z => (and_iff_left_of_imp ((h.law.1.pair i).1.1 z)).symm,i⟩

theorem totals (h : RepresentativeLaw Q p W ρ) (a : Alphabet m n J)
    (k : n ∈ₘ ωₘ) (i : edge ρ A x) (p' : 0 < d) (s : Samples ρ m n J d.val A T)
    (r : Sub D J) (o : Rows T D U) (v' : Mass ρ m n A D v) :
    Approx v p' (card U) (card D) := by
  have kj := Column.k_subset (k_nat n k).power a.sub
  have kd := k_nat _ (nat822.mp d.ok)
  have kt := Column.k_subset (kj.product kd) s.sub
  have l := Column.k_subset kj r
  let P := fun E => ∀ V y, Rows T E V → Mass ρ m n A E y →
    ∃ c b, SizeAt V c ∧ SizeAt E b ∧ Close y d.val c b
  have spec' (E V y : M) (le : KFin E) (lv : KFin V) :
      (∃ c b, SizeAt V c ∧ SizeAt E b ∧ Close y d.val c b) ↔
        Approx y p' (card V) (card E) := by
    constructor
    · rintro ⟨c,b,f,j',g⟩
      obtain rfl := (sizeAt lv).mp f
      obtain rfl := (sizeAt le).mp j'
      exact (close_iff p').mp g
    · exact fun z => ⟨_,_,(sizeAt lv).mpr rfl,(sizeAt le).mpr rfl,(close_iff p').mpr z⟩
  suffices w : P D from (spec' _ _ _ l (Column.k_subset kt o.sub)).mp (w _ _ o v')
  refine kfin_ind l P (by iu884_formula) ?_ ?_
  · rintro V y b ⟨F,Z,g,q,e⟩
    apply (spec' _ _ _ k_empty (Column.k_subset kt b.sub)).mpr
    have emp : IU845.EmptySet Z := by
      intro z hz
      obtain ⟨_,j',w,_⟩ := (g _).mp ((q z).mp hz).2
      exact zero j' w
    rw [b.empty,empty_card]
    exact ⟨h.law.2.1 _ _ emp e _,0,.inl rfl,(0+0 : Amount M).nonneg⟩
  intro E j F t u b ih V y f g
  by_cases w : j ∈ₘ E
  · have eq : F = E := ZF.ext fun i => (b i).trans
      (or_iff_left_of_imp (fun z => z.symm ▸ w))
    subst F
    exact ih V y f g
  have le := Column.k_subset l t
  obtain ⟨R,z⟩ := rows T E
  obtain ⟨S',z'⟩ := slice s.sub j
  obtain ⟨x',i'⟩ := mass (m:=m) h k i E
  obtain ⟨v'',j'⟩ := weight (m:=m) h k i j
  have b' := (spec' _ _ _ le (Column.k_subset kt z.sub)).mp (ih _ _ z i')
  have c' := approx_one p' (j'.unit h) (s.tallies h (r _ u) j' z')
  obtain ⟨ad,lx,ly⟩ := mass_add h a (sub_trans t r) (r _ u) w b i' j' g
  apply (spec' _ _ _ (le.add b) (Column.k_subset kt f.sub)).mpr
  rw [z.add kt b w f z' (Column.k_subset kd (z'.sub s.sub)),card_add le b w]
  exact b'.add c' ad (i'.unit h) (j'.unit h) (g.unit h) lx ly

