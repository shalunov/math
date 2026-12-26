import IU841Fraction
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

variable {h : d.ZF} {b : Money h}

def ratioEntry (d : Data M) (b a i j : M) :=
  ∃ u v r s, IU842.rat d.z d.w u v ∧ ¬ IU842.G b u v ∧
    IU842.nprod d.w i u r ∧ IU842.nprod d.w j v s ∧ IU842.G a r s

def ratioCode (d : Data M) (b a x : M) :=
  IU842.cut d.z d.w x ∧ ∀ i j, IU842.rat d.z d.w i j →
    (IU842.G x i j ↔ ratioEntry d b a i j)

theorem entryIff (b a : Money h) (p : Frac h) :
    ratioEntry d b.val a.val p.n.val p.d.val ↔
      ∃ t : Frac h, ¬ t.below b.val ∧ (p*t).below a.val := by
  constructor
  · rintro ⟨u,v,r,s,uv,nb,ru,sv,ar⟩
    let t := Q.ofRat (zf842 h) uv
    rw [(zf842 h).prodUnique ru (NN.mul p.n t.n),
      (zf842 h).prodUnique sv (NN.mul p.d t.d)] at ar
    exact ⟨t,nb,ar⟩
  · rintro ⟨t,nt,e⟩
    exact ⟨_,_,_,_,t.ratOf,nt,NN.mul p.n t.n,NN.mul p.d t.d,e⟩

theorem ratioExists (pb : 0 < b) (a : Money h) :
    ∃ y : Money h, ∀ p : Frac h, p.below y.val ↔
      ∃ t : Frac h, ¬ t.below b.val ∧ (p*t).below a.val := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h
  obtain ⟨r,cr,er⟩ := z.makeCut (ratioEntry d b.val a.val) (by fm)
    (fun p => ∃ t : Frac h, ¬ t.below b.val ∧ (p*t).below a.val)
    (entryIff b a) (by
      obtain ⟨w,wp,wb⟩ := lowerFraction pb
      obtain ⟨u,nu⟩ := z.bound a.ok
      refine ⟨u * recip w wp,?_⟩
      rintro ⟨t,nt,e⟩
      have wt := realReflect (wb.trans (le_of_not_gt (mt (Mass.read_lt t b).mpr nt)))
      exact nu (z.lowerQ a.ok e ((restore wp u).2.trans (qmulLeft _ wt)))) (by
      rintro p q ⟨t,nt,e⟩ lt
      exact ⟨t,nt,z.downQ a.ok e (qmulStrict lt (qltUpper pb nt))⟩) (by
      rintro p ⟨t,nt,e⟩
      obtain ⟨q,qa,lt⟩ := z.upQ a.ok e
      have pos := qltUpper pb nt
      exact ⟨_,⟨t,nt,z.lowerQ a.ok qa (restore pos q).1⟩,(qmulSwap pos _ _).mp lt⟩)
  exact ⟨⟨r,cr⟩,er⟩

def ratio (pb : 0 < b) (a : Money h) : Money h := (ratioExists pb a).choose

theorem readRatio (pb : 0 < b) (a : Money h) (p : Frac h) :
    p.below (ratio pb a).val ↔ ∃ t : Frac h, ¬ t.below b.val ∧ (p*t).below a.val :=
  (ratioExists pb a).choose_spec p

theorem ratioIff (pb : 0 < b) (a : Money h) (r : M) :
    ratioCode d b.val a.val r ↔ r = (ratio pb a).val := by
  have e (i j : M) (ij : IU842.rat d.z d.w i j) :
      IU842.G (ratio pb a).val i j ↔ ratioEntry d b.val a.val i j := by
    let p := Q.ofRat (zf842 h) ij
    exact (readRatio pb a p).trans (entryIff b a p).symm
  exact ⟨fun c => (zf842 h).cutExt c.1 (ratio pb a).ok fun i j ij =>
    (c.2 _ _ ij).trans (e _ _ ij).symm,fun t => t.symm ▸
      (show ratioCode d b.val a.val (ratio pb a).val from ⟨(ratio pb a).ok,e⟩)⟩

theorem ratioZero (pb : 0 < b) : ratio pb 0 = 0 := by
  have z := zf842 h
  refine le_antisymm (z.compareCuts (ratio pb 0).ok z.zeroCut ?_) (Mass.nn _)
  intro p e
  obtain ⟨_,_,e'⟩ := (readRatio pb 0 p).mp e
  exact (z.noEmptyEntry _ _ e').elim

theorem ratioSelf (pb : 0 < b) : ratio pb b = 1 := by
  have z := zf842 h
  apply le_antisymm
  · apply z.compareCuts (ratio pb b).ok (1 : Money h).ok
    intro p e
    obtain ⟨t,nt,pt⟩ := (readRatio pb b p).mp e
    apply (Mass.isOne.2 _ _ p.ratOf).mpr
    apply (Q.ltOne p).mp
    by_contra no
    exact nt (z.lowerQ b.ok pt ((qmulUnit t).2.trans (qmulRight (Q.le_of_not_lt no) t)))
  · apply z.compareCuts (1 : Money h).ok (ratio pb b).ok
    intro p e
    have lt := (Q.ltOne p).mpr ((Mass.isOne.2 _ _ p.ratOf).mp e)
    obtain ⟨t,tp,pt⟩ := Q.increment lt
    obtain ⟨w,wp,wb⟩ := lowerFraction pb
    have dw : 0 < t*w := (Q.positive _).mpr
      (mul_pos ((Q.positive _).mp tp) ((Q.positive _).mp wp))
    obtain ⟨a,ab,na⟩ := z.gridCeiling b.ok (t*w) dw
    let q := a + t*w
    have wq : w ≤ q := realReflect (wb.trans (le_of_not_gt (mt (Mass.read_lt q b).mpr na)))
    have bound : p*q + t*w ≤ a + t*w := (Q.plusLe le_rfl (qmulLeft t wq)).trans
      ((qmulSum p t q).2.trans ((qmulRight pt q).trans (qmulUnit q).1))
    have mb := Mass.realLe bound
    rw [realAdd h,realAdd h] at mb
    have ma : Mass.real (p*q) ≤ Mass.real a := le_of_add_le_add_right mb
    refine (readRatio pb b p).mpr ⟨q,na,(Mass.read_lt _ _).mpr (lt_of_le_of_lt ma ?_)⟩
    rcases ab with az|ab
    · have u := Mass.realLe (Q.leZero az)
      rw [Mass.realZero] at u
      exact lt_of_le_of_lt u pb
    · exact (Mass.read_lt _ _).mp ab
end
end IU841.Link
