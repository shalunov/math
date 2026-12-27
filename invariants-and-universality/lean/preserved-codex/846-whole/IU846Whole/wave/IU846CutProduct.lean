import IU846OneTest

/-! Multiplication of the model's rounded lower cuts. A nonnegative rational
p belongs to the product x·b exactly when some positive rational t below b
satisfies p/t < x. The code uses internal natural products only. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU842 (NN Mass Q)
namespace IU846.Weight
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
noncomputable section
variable {z : d.ZF}

def term (d : Data M) (x b i j : M) :=
  ∃ u v r s, IU842.rat d.z d.w u v ∧ u ≠ d.z ∧ IU842.G b u v ∧
    IU842.nprod d.w i v r ∧ IU842.nprod d.w j u s ∧ IU842.G x r s

def productCode (d : Data M) (x b c : M) :=
  IU842.cut d.z d.w c ∧ ∀ i j, IU842.rat d.z d.w i j →
    (IU842.G c i j ↔ term d x b i j)

def entry (x b : Money z) (p : Frac z) :=
  ∃ t : Frac z, ∃ pt : 0 < t, t.below b.val ∧ (p * recip t pt).below x.val

theorem termIff (x b : Money z) (p : Frac z) :
    term d x.val b.val p.n.val p.d.val ↔ entry x b p := by
  constructor
  · rintro ⟨u,v,r,s,uv,nz,ub,rr,ss,rx⟩
    let t := Q.ofRat (zf842 z) uv
    have pt : 0 < t := (Q.positive t).mpr (((zf842 z).zeroLe uv.1).resolve_right nz)
    rw [(zf842 z).prodUnique rr (NN.mul p.n t.d),
        (zf842 z).prodUnique ss (NN.mul p.d t.n)] at rx
    exact ⟨t,pt,ub,rx⟩
  · rintro ⟨t,pt,tb,qx⟩
    exact ⟨_,_,_,_,t.ratOf,NN.ne_zero ((Q.positive t).mp pt),tb,
      NN.mul p.n t.d,NN.mul p.d t.n,qx⟩

theorem aboveCut {b : Money z} {t v : Frac z} (tb : t.below b.val) (vb : ¬v.below b.val) :
    t < v := (Q.compareOr t v).resolve_right fun le =>
      vb ((zf842 z).lowerQ b.ok tb le)

theorem divLess {t : Frac z} (pt : 0 < t) (p q : Frac z) :
    p * recip t pt < q ↔ p < q*t := by
  constructor
  · exact fun lt => lt_of_le_of_lt (restore pt p).2 (qmulStrict lt pt)
  · have rt : 0 < recip t pt := (Q.positive _).mpr t.pos
    intro lt
    apply lt_of_lt_of_le (qmulStrict lt rt)
    have ew : q.n*t.n*t.d*q.d = q.n*(q.d*t.d*t.n) := by ac_rfl
    exact ew.le

theorem productExists (x b : Money z) :
    ∃ c : Money z, ∀ p : Frac z, p.below c.val ↔ entry x b p := by
  have : Nonempty M := ⟨d.z⟩
  have h := zf842 z
  obtain ⟨c,cc,ec⟩ := h.makeCut (term d x.val b.val) (by fm)
    (entry x b) (termIff x b) (by
      obtain ⟨q,nq⟩ := h.bound x.ok
      obtain ⟨v,nv⟩ := h.bound b.ok
      refine ⟨q*v,?_⟩
      rintro ⟨t,pt,tb,dv⟩
      exact ((divLess pt _ _).mp (aboveCut (b := x) dv nq)).not_ge
        (qmulLeft q (aboveCut (b := b) tb nv).le)) (by
      rintro p q ⟨t,pt,tb,qx⟩ pq
      exact ⟨t,pt,tb,h.lowerQ x.ok qx (qmulRight pq.le _)⟩) (by
      rintro p ⟨t,pt,tb,px⟩
      obtain ⟨s,sx,ps⟩ := h.upQ x.ok px
      have le : s*t*recip t pt ≤ s := by
        have ew : s.n*t.n*t.d*s.d = s.n*(s.d*t.d*t.n) := by ac_rfl
        exact ew.le
      exact ⟨s*t,⟨t,pt,tb,h.lowerQ x.ok sx le⟩,(divLess pt _ _).mp ps⟩)
  exact ⟨⟨c,cc⟩,ec⟩

def times (x b : Money z) : Money z := (productExists x b).choose

theorem readTimes (x b : Money z) (p : Frac z) :
    p.below (times x b).val ↔ entry x b p := (productExists x b).choose_spec p

theorem codeIff (x b : Money z) (c : M) :
    productCode d x.val b.val c ↔ c = (times x b).val := by
  have read (i j : M) (ij : IU842.rat d.z d.w i j) :
      IU842.G (times x b).val i j ↔ term d x.val b.val i j := by
    let p := Q.ofRat (zf842 z) ij
    exact (readTimes x b p).trans (termIff x b p).symm
  exact ⟨fun a => (zf842 z).cutExt a.1 (times x b).ok
    (fun i j ij => (a.2 _ _ ij).trans (read _ _ ij).symm),
    fun a => a.symm ▸ (show productCode d x.val b.val (times x b).val from
      ⟨(times x b).ok,read⟩)⟩

end
end IU846.Weight
