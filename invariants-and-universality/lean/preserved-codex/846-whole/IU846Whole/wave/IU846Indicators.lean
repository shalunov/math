import IU846Evaluation

/-! Countable additivity for a zero-one rule. For each internal sequence
we realize all the values at one point (which depends on the sequence). -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU842 (D allY)
namespace IU846
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

structure Setting (d : Data M) : Prop where
  zf : d.ZF
  ad : d.AD
  cantor : spec d.C (fn d.N (el d.b))
  zero : d.num d.O
  zeroDigits : ∀ n, d.N n → ap d.O n d.z
  unitCode : d.eps d.z d.I
  quotientMap : fn (el d.C) (el d.Y) d.q
  fibers : ∀ y, E y d.Y → (∃ x, ap d.q x y) ∧
    ∃ f, fn (fun x => ap d.q x y) d.N f ∧
      ∀ x t n, ap f x n → ap f t n → x = t

def coherent (d : Data M) (P : M → Prop) :=
  ∀ f, fn d.N (allY d.Y) f → ∃ y, E y d.Y ∧ ∀ i a, ap f i a → (P a ↔ E y a)

theorem coherent.extra {P : M → Prop} (co : coherent d P) (z : d.ZF)
    {f a : M} (ff : fn d.N (allY d.Y) f) (ay : sub a d.Y) :
    ∃ y, E y d.Y ∧ (P a ↔ E y a) ∧ ∀ i b, ap f i b → (P b ↔ E y b) := by
  have : Nonempty M := ⟨d.z⟩
  let R (i b : M) := (i = d.z ∧ b = a) ∨ ∃ j, d.N j ∧ sc j i ∧ ap f j b
  have no (j : M) (s : sc j d.z) : False := (z.empty j).mp ((s _).mpr (.inr rfl))
  have uniq (i : M) (ni : d.N i) : ∃! b, R i b := by
    rcases z.zeroOrSucc i ni with e|⟨j,nj,sj⟩
    · subst i
      refine ⟨a,.inl ⟨rfl,rfl⟩,?_⟩
      rintro b (⟨_,rfl⟩|⟨j,_,s,_⟩)
      · rfl
      · exact (no j s).elim
    obtain ⟨b,⟨_,jb⟩,_⟩ := ff.2 j nj
    refine ⟨b,.inr ⟨j,nj,sj,jb⟩,?_⟩
    rintro u (⟨rfl,_⟩|⟨k,nk,sk,ku⟩)
    · exact (no _ sj).elim
    have eq : (⟨k,nk⟩ : NatI z).next = (⟨j,nj⟩ : NatI z).next :=
      IU842.NN.ext (((zf842 z).uniqueSucc (IU842.NN.step (⟨k,nk⟩ : NatI z)) sk).trans
        ((zf842 z).uniqueSucc (IU842.NN.step (⟨j,nj⟩ : NatI z)) sj).symm)
    rw [← IU842.NN.addOne,← IU842.NN.addOne] at eq
    have kj : k = j := congrArg IU842.NN.val (add_right_cancel eq)
    exact apUnique ff (kj ▸ ku) jb
  have ty : ∀ i b, d.N i → R i b → allY d.Y b := by
    rintro i b _ (⟨_,rfl⟩|⟨j,_,_,jb⟩)
    · exact ay
    · exact (apTyped ff.1 jb).2
  obtain ⟨g,fg,eg⟩ := (zf842 z).assign d.w R (by fm) _ uniq ty
  obtain ⟨y,yy,h⟩ := co g (fn842.mp fg)
  refine ⟨y,yy,h _ _ ((eg _ _).mpr ⟨z.inductiveNat.1,.inl ⟨rfl,rfl⟩⟩),?_⟩
  intro i b ib
  have ni := (apTyped ff.1 ib).1
  obtain ⟨j,nj,s⟩ := (zf842 z).next ni
  exact h _ _ ((eg j b).mpr ⟨nj,.inr ⟨i,ni,s,ib⟩⟩)

theorem coherent.three {P : M → Prop} (co : coherent d P) (z : d.ZF)
    {a b c : M} (ay : sub a d.Y) (by' : sub b d.Y) (cy : sub c d.Y) :
    ∃ y, E y d.Y ∧ (P a ↔ E y a) ∧ (P b ↔ E y b) ∧ (P c ↔ E y c) := by
  have : Nonempty M := ⟨d.z⟩
  let R (i x : M) := (i = d.z ∧ x = a) ∨ (i ≠ d.z ∧ x = b)
  have u : ∀ i, d.N i → ∃! x, R i x := by
    intro i _
    by_cases e : i = d.z
    · exact ⟨a,.inl ⟨e,rfl⟩,fun _ p => (p.resolve_right fun r => r.1 e).2⟩
    · exact ⟨b,.inr ⟨e,rfl⟩,fun _ p => (p.resolve_left fun r => e r.1).2⟩
  have ty : ∀ i x, d.N i → R i x → allY d.Y x := by
    rintro i x _ (⟨_,rfl⟩|⟨_,rfl⟩)
    · exact ay
    · exact by'
  obtain ⟨f,ff,ef⟩ := (zf842 z).assign d.w R (by fm) _ u ty
  obtain ⟨y,yy,ec,h⟩ := co.extra z (fn842.mp ff) cy
  have nz := z.inductiveNat.1
  exact ⟨y,yy,h _ _ ((ef _ _).mpr ⟨nz,.inl ⟨rfl,rfl⟩⟩),
    h _ _ ((ef _ _).mpr ⟨nextN z nz z.one,.inr ⟨(diff z).symm,rfl⟩⟩),ec⟩

theorem indicator (h : Setting d) {P : M → Prop} (dp : IU842.D₁ P) (co : coherent d P) :
    ∃ p, d.prob d.Y p ∧ twoValued d p ∧ ∀ a, sub a d.Y → (ap p a d.I ↔ P a) := by
  have : Nonempty M := ⟨d.z⟩
  have z := h.zf
  have f := zf842 z
  have F := f.fullField d.Y
  have nz := h.zero
  have ni := h.unitCode.1
  have ne : d.I ≠ d.O := by
    intro eq
    have e := h.unitCode.2.1
    rw [eq] at e
    exact diff z (apUnique nz.1 (h.zeroDigits _ z.inductiveNat.1) e)
  have zeroLo {v : M} (_ : d.num v) : le d.O v := by
    intro i a b ia _
    obtain rfl := apUnique nz.1 ia (h.zeroDigits _ (apTyped nz.1.1 ia).1)
    exact fun x e => ((z.empty x).mp e).elim
  have self {v : M} (n : d.num v) : le v v := by
    intro i a b ia ib
    exact apUnique n.1 ia ib ▸ subRefl _
  have left {v : M} (n : d.num v) : d.plus d.O v v := by
    refine ⟨nz,n,n,?_⟩
    intro i a b c ia ib ic
    obtain rfl := apUnique nz.1 ia (h.zeroDigits _ (apTyped nz.1.1 ia).1)
    let B : NatI z := ⟨b,(apTyped n.1.1 ib).2⟩
    have add := addVal z 0 B
    rw [zero_add] at add
    exact ⟨b,add,.inl (apUnique n.1 ib ic)⟩
  have right : d.plus d.I d.O d.I := by
    refine ⟨ni,nz,ni,?_⟩
    intro i a b c ia ib ic
    obtain rfl := apUnique nz.1 ib (h.zeroDigits _ (apTyped nz.1.1 ib).1)
    exact ⟨a,addZero z (apTyped ni.1.1 ia).2,.inl (apUnique ni.1 ia ic)⟩
  let R (a v : M) := (P a → v = d.I) ∧ (¬ P a → v = d.O)
  have dr : IU842.D₂ R := D.and (D.imp dp (by fm)) (D.imp (D.not dp) (by fm))
  have u : ∀ a, sub a d.Y → ∃! v, R a v := by
    intro a _
    by_cases p : P a
    · exact ⟨d.I,⟨fun _ => rfl,fun e => (e p).elim⟩,fun _ r => r.1 p⟩
    · exact ⟨d.O,⟨fun e => (p e).elim,fun _ => rfl⟩,fun _ r => r.2 p⟩
  have ty : ∀ a v, sub a d.Y → R a v → d.num v := by
    intro a v _ r
    by_cases p : P a
    · exact (r.1 p).symm ▸ ni
    · exact (r.2 p).symm ▸ nz
  obtain ⟨p,fp,e⟩ := f.assignOn (allNamed z d.Y) R dr d.num u ty
  have g := fn842.mp fp
  have pos : ∀ a, sub a d.Y → P a → ap p a d.I :=
    fun _ ay t => (e _ _).mpr ⟨ay,fun _ => rfl,fun n => (n t).elim⟩
  have neg : ∀ a, sub a d.Y → ¬ P a → ap p a d.O :=
    fun _ ay t => (e _ _).mpr ⟨ay,fun n => (t n).elim,fun _ => rfl⟩
  have zy : sub d.z d.Y := fun x a => ((z.empty _).mp a).elim
  obtain ⟨x,xy,ez,ey,_⟩ := co.three z zy (subRefl _) zy
  refine ⟨p,⟨⟨g,neg _ zy (fun t => (z.empty _).mp (ez.mp t)),?_,?_⟩,
    pos _ (subRefl _) (ey.mpr xy)⟩,?_,?_⟩
  · intro a b x y ax by' dis
    obtain ⟨c,cy,ec⟩ := f.fieldUnion F (apTyped g.1 ax).1 (apTyped g.1 by').1
    obtain ⟨r,_,ea,eb,eu⟩ := co.three z (apTyped g.1 ax).1 (apTyped g.1 by').1 cy
    by_cases ra : E r a
    · rw [((e _ _).mp ax).2.1 (ea.mpr ra),
        ((e _ _).mp by').2.2 (fun t => dis ⟨_,ra,eb.mp t⟩)]
      exact ⟨c,d.I,ec,pos _ cy (eu.mpr ((ec _).mpr (.inl ra))),right⟩
    rw [((e _ _).mp ax).2.2 (mt ea.mp ra)]
    by_cases rb : E r b
    · rw [((e _ _).mp by').2.1 (eb.mpr rb)]
      exact ⟨c,d.I,ec,pos _ cy (eu.mpr ((ec _).mpr (.inr rb))),left ni⟩
    rw [((e _ _).mp by').2.2 (mt eb.mp rb)]
    exact ⟨c,d.O,ec,neg _ cy (fun t => ((ec _).mp (eu.mp t)).elim ra rb),left nz⟩
  · intro H fh _
    obtain ⟨a,ay,ua⟩ := F.unions H (fn842.mpr fh)
    obtain ⟨r,_,ea,go⟩ := co.extra z fh ay
    by_cases ra : E r a
    · obtain ⟨i,b,_,ib,rb⟩ := (ua _).mp ra
      refine ⟨a,d.I,(toUn fh).mp ua,pos _ ay (ea.mpr ra),ni,?_,fun _ _ ub =>
        ub d.I ⟨i,b,ib,pos _ (apTyped fh.1 ib).2 ((go _ _ ib).mpr rb)⟩⟩
      rintro v ⟨_,c,_,cv⟩
      by_cases pc : P c
      · rw [((e _ _).mp cv).2.1 pc]
        exact self ni
      rw [((e _ _).mp cv).2.2 pc]
      exact zeroLo ni
    refine ⟨a,d.O,(toUn fh).mp ua,neg _ ay (mt ea.mp ra),nz,?_,fun _ nv _ => zeroLo nv⟩
    rintro v ⟨i,c,ic,cv⟩
    have nc : ¬ P c := fun pc => ra ((ua _).mpr
      ⟨i,c,(apTyped fh.1 ic).1,ic,(go _ _ ic).mp pc⟩)
    rw [((e _ _).mp cv).2.2 nc]
    exact self nz
  · intro a y ay
    by_cases t : P a
    · exact .inr (((e _ _).mp ay).2.1 t)
    exact .inl (((e _ _).mp ay).2.2 t)
  · intro a ay
    exact ⟨fun t => Classical.byContradiction fun n => ne (((e _ _).mp t).2.2 n),pos _ ay⟩

theorem Setting.inputs (h : Setting d) : ∃ K, d.Inputs K := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨x,fx,_⟩ := (zf842 h.zf).assign d.w (fun _ v => v = d.z) (by fm) (el d.b)
    (fun _ _ => ⟨_,rfl,fun _ e => e⟩) (fun _ _ _ e => e.symm ▸ (bit h.zf _).mpr (.inl rfl))
  obtain ⟨y,⟨yy,_⟩,_⟩ := h.quotientMap.2 x ((h.cantor x).mpr (fn842.mp fx))
  obtain ⟨K,p,_⟩ := indicator h (P := E y) (by fm) (fun _ _ => ⟨y,yy,fun _ _ _ => Iff.rfl⟩)
  exact ⟨K,h.zf,h.ad,h.cantor,h.zero,h.zeroDigits,h.unitCode,h.quotientMap,h.fibers,p⟩

end IU846
