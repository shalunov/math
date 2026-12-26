import IU841CommonTest
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}


open IU842 (mass cyl)
variable {P p t A B D U H J : M}
variable {h : d.Inputs K}
variable {z : d.ZF} {u v w r' : NatI z → Money z} {F G H' : M}

def Above (X F i A : M) := ∀ x, IU842.e x A ↔ IU842.e x X ∧
  ∃ j, IU842.G F x j ∧ IU842.e i j

structure Counts (z : d.ZF) (X m F : M) (u v : NatI z → Money z) : Prop where
  sum : Sums z u v
  level : ∀ (i : NatI z) A, Above X F i.val A → mass (zf842 z) m A = u i

def CountsAt (d : Data M) (X m F n b : M) :=
  ∃ q, IU842.fn q (IU842.N d.w) (IU842.cut d.z d.w) ∧
    IU842.G q d.z d.z ∧ IU842.G q n b ∧
    ∀ i j a c A r, IU842.succ i j → IU842.G q i a → IU842.G q j c →
      Above X F i A → IU842.G m A r → IU842.plus d.z d.w a r c

theorem aboveExists (z : d.ZF) (X F i : M) : ∃ A, Above X F i A := by
  have : Nonempty M := ⟨d.z⟩
  exact (zf842 z).sep X (fun x => ∃ j, IU842.G F x j ∧ IU842.e i j) (by fm)

theorem aboveRead (ff : fn (el X) d.N F) {i : M} (a : Above X F i A)
    (xy : ap F x y) : E x A ↔ E i y :=
  (a _).trans ⟨fun ⟨_,_,xy',ij⟩ => apUnique ff xy' xy ▸ ij,
    fun ij => ⟨(apTyped ff.1 xy).1,_,xy,ij⟩⟩

theorem countsExist (z : d.ZF) (lm : IU842.law d.z d.w (allY X) m) (F : M) :
    ∃ u v, Counts z X m F u v := by
  have : Nonempty M := ⟨d.z⟩
  let Z := zf842 z
  obtain ⟨f,ff,ef⟩ := Z.assign d.w (fun i r => ∃ A, Above X F i A ∧ IU842.G m A r)
    (by fm) (IU842.cut d.z d.w) (by
      intro i _
      obtain ⟨A,a⟩ := aboveExists z X F i
      have ax : sub A X := fun _ e => ((a _).mp e).1
      refine ⟨_,⟨A,a,Z.atMass lm ax⟩,?_⟩
      rintro r ⟨B,b,br⟩
      obtain rfl := Z.ext (x := B) (y := A) fun t => (b t).trans (a t).symm
      exact (Z.valMass lm br).symm)
    (fun _ _ _ ⟨_,_,ar⟩ => (lm.1.typed ar).2)
  let u (i : NatI z) := mass Z f i.val
  have ev (i : NatI z) : ap f i.val (u i).val := by
    unfold u IU842.mass
    obtain ⟨r,ir⟩ := ff.val i.nat
    have ex : ∃ b : Money z, IU842.G f i.val b.val := ⟨⟨r,(ff.typed ir).2⟩,ir⟩
    simp only [dite_eq_left ex]
    exact ex.choose_spec
  obtain ⟨v,s⟩ := sumsExist z (u := u) ⟨f,ff,ev⟩
  refine ⟨u,v,s,?_⟩
  intro i A a
  have ax : sub A X := fun _ e => ((a _).mp e).1
  exact Mass.ext (ff.unique ((ef _ _).mpr ⟨i.nat,A,a,Z.atMass lm ax⟩) (ev i) i.nat)

theorem Counts.iffAt (c : Counts z X m F u v) (lm : IU842.law d.z d.w (allY X) m)
    (n : NatI z) (b : M) : CountsAt d X m F n.val b ↔ b = (v n).val := by
  have Z := zf842 z
  constructor
  · rintro ⟨q,fq,qz,qb,qn⟩
    let a (i : NatI z) := mass Z q i.val
    have ev (i : NatI z) : ap q i.val (a i).val := by
      unfold a IU842.mass
      obtain ⟨r,ir⟩ := fq.val i.nat
      have ex : ∃ b : Money z, IU842.G q i.val b.val := ⟨⟨r,(fq.typed ir).2⟩,ir⟩
      simp only [dite_eq_left ex]
      exact ex.choose_spec
    have e : a n = v n := by
      apply trackEq z (u := a) ⟨q,fq,ev⟩ c.sum.tr n
      · rw [c.sum.zero]
        exact Mass.ext (fq.unique (ev 0) qz Z.zero)
      intro i _ ih
      obtain ⟨A,aa⟩ := aboveExists z X F i.val
      have p := qn _ _ _ _ _ _ i.step (ev i) (ev i.next) aa
        (Z.atMass lm (fun _ e => ((aa _).mp e).1))
      rw [c.level _ _ aa,ih] at p
      rw [c.sum.next]
      exact Mass.ext (Z.plusUnique p (Mass.sum _ _))
    exact (fq.unique qb (ev n) n.nat).trans (congrArg Mass.val e)
  · rintro rfl
    obtain ⟨q,fq,ev⟩ := c.sum.tr
    refine ⟨q,fq,?_,ev n,?_⟩
    · have e := ev 0
      rw [c.sum.zero] at e
      exact e
    intro i j a b A r sj ia jb aa ar
    let k : NatI z := ⟨i,(fq.typed ia).1⟩
    rw [z.unique sj k.step] at jb
    rw [fq.unique ia (ev k) k.nat,fq.unique jb (ev k.next) k.next.nat,c.sum.next,
      ← Z.valMass lm ar,c.level k _ aa]
    exact Mass.sum _ _
end
end IU841.Link
