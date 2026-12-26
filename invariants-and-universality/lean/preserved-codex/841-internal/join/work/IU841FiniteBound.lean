import IU841ChangeTape
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

variable {P f g m r L : M}
open IU842 (allY)

variable {s k : M}

theorem sumBound (h : d.Inputs K) (nm : d.N m) (sk : sc m k) (fs : fn (el k) d.num s)
    (sz : ap s d.z d.O) (sv : ap s m v) (N : NatI h.zf)
    (step : ∀ i, E i m → ∃ j a c t, sc i j ∧ ap s i a ∧ ap s j c ∧
      d.plus a t c ∧ ∀ w : Money h.zf, matchCut d t w.val → w ≤ grid h 0 N)
    (p : Money h.zf) (vp : matchCut d v p.val) :
    p ≤ grid h 0 (N*⟨m,nm⟩) := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  obtain ⟨f,cf⟩ := toCuts h (IU842.named.ofSet k) fs
  let P (i : NatI h.zf) := ∀ t : Money h.zf, ap f i.val t.val → t ≤ grid h 0 (N*i)
  let R (i : M) := ∀ t j b, IU842.G f i t → IU842.nprod d.w N.val i j →
    gridCode d d.z j b → IU842.sub t b
  have eq (i : NatI h.zf) : P i ↔ R i.val := by
    constructor
    · intro u t j b it ij gb
      rw [z.prodUnique ij (NN.mul N i)] at gb
      obtain rfl := (gridCodeIff h 0 (N*i) b).mp gb
      exact u ⟨t,(apTyped cf.cut.1 it).2⟩ it
    · intro u t it
      exact u _ _ _ it (NN.mul N i) ((gridCodeIff h 0 (N*i) _).mpr rfl)
  refine internalInd h.zf P R (by fm) eq ?_ ?_ ⟨m,nm⟩ p (cf.forward h sv vp)
  · intro t st
    have e : t = 0 := Mass.ext (apUnique cf.cut st (cf.forward h sz (matchZero h)))
    rw [e,mul_zero,gridZero]
  · intro i ih u su
    have ik := (apTyped cf.cut.1 su).1
    have im : E i.val m := by
      rcases (sk _).mp ik with w|w
      · exact z.transNat nm _ w _ (NN.nextGt i)
      · rw [← w]; exact NN.nextGt i
    obtain ⟨j,a,c,t,sj,ia,jc,atc,bd⟩ := step i.val im
    obtain rfl := h.zf.unique sj i.step
    obtain ⟨r,ar,_⟩ := matchExists h atc.1
    obtain ⟨b,tb,_⟩ := matchExists h atc.2.1
    let A : Money h.zf := ⟨r,ar.2.1⟩
    let B : Money h.zf := ⟨b,tb.2.1⟩
    have e : u = A + B := Mass.ext (z.plusUnique
      ((matchPlus h ar tb (cf.matchAt jc su)).mp atc) (Mass.sum _ _))
    rw [e,NN.mulNext,gridAdd]
    exact add_le_add (ih A (cf.forward h ia ar)) (bd B tb)

theorem lowerFinite (h : d.Inputs K) {X n r : M} (l : d.law (allY X) L)
    (N : NatI h.zf) (a : M) (xa : ap L X a) (b : Money h.zf)
    (ab : matchCut d a b.val) (bound : b ≤ grid h 0 N)
    (nn : d.N n) (lo : d.lower X L f n r)
    {U : M} (upper : matchCut d U (grid h 0 N).val) : le r U := by
  obtain ⟨nr,m,k,s,v,im,sk,fs,sz,sv,st,off⟩ := lo
  let i : NatI h.zf := ⟨n,nn⟩
  have nm := (apTyped h.unitCode.1.1.1 im).2
  have nv := (apTyped fs.1 sv).2
  obtain ⟨p,fp⟩ := realize h nv
  have bd := sumBound h nm sk fs sz sv N (fun j ej => by
    obtain ⟨l',u,c,t,sj,ju,jc,⟨q,_,qt⟩,add⟩ := st j ej
    have ta := lawMono h (allNamed h.zf X) ((zf842 h.zf).fullField X)
      l qt xa (apTyped l.1.1 qt).1
    exact ⟨l',u,c,t,sj,ju,jc,add,fun _ m' =>
      le_trans ((matchOrder h m' ab).mp ta) bound⟩) p ((matchIff h).mpr ⟨nv,p.ok,fp⟩)
  have dm : (⟨m,nm⟩ : NatI h.zf) = Dn h i := (valueAt h.zf _ im).symm
  rw [dm] at bd
  obtain ⟨q,fq⟩ := realize h nr
  have rq : matchCut d r q.val := (matchIff h).mpr ⟨nr,q.ok,fq⟩
  apply (matchOrder h rq upper).mpr
  change q ≤ grid h 0 N
  apply fitsLe h fq
  intro j
  apply (lowMono h nr (show j ≤ i+j from le_add_of_nonneg_left (NN.nonneg _))).trans
  unfold low
  rw [valueAt h.zf nr.1 (k := dig h.zf nv.1 j)
    (off _ _ _ (addVal h.zf i j) (digitAt h.zf nv.1 j)),← dividedGrid]
  apply (Mass.divMono (denomPos h i) ((fp j).1.trans bd)).trans
  rw [dividedGrid,add_zero]
  apply Mass.realLe
  change N*Dn h i * Dn h 0 ≤ N*Dn h i
  rw [denomZero,mul_one]
end
end IU841.Link
