import IU841Portion
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

variable {s m k L : M}

theorem partialBound (h : d.Inputs K) (nm : d.N m) (sk : sc m k) (fs : fn (el k) d.num s)
    (sz : ap s d.z d.O) (sv : ap s m v)
    (step : ∀ i, E i m → ∃ j a c t, sc i j ∧ ap s i a ∧ ap s j c ∧
      le t d.I ∧ d.plus a t c) (p : Money h.zf) (vp : matchCut d v p.val) :
    p ≤ grid h 0 ⟨m,nm⟩ := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  let P (i : NatI h.zf) := ∀ a, ap s i.val a → ∀ t : Money h.zf, matchCut d a t.val →
    t ≤ grid h 0 i
  let R (i : M) := ∀ a t b, IU842.G s i a → matchCut d a t →
    gridCode d d.z i b → IU842.sub t b
  have eq (i : NatI h.zf) : P i ↔ R i.val := by
    constructor
    · intro f a t b ia at' gb
      obtain rfl := (gridCodeIff h 0 i b).mp gb
      exact f _ ia ⟨t,at'.2.1⟩ at'
    · intro f a ia t at'
      exact f _ _ _ ia at' ((gridCodeIff h 0 i _).mpr rfl)
  refine internalInd h.zf P R (by fm) eq ?_ ?_ ⟨m,nm⟩ _ sv p vp
  · intro a sa t at'
    obtain rfl := apUnique fs sa sz
    have e : t = 0 := Mass.ext ((matchExists h h.zero).unique at' (matchZero h))
    rw [e,gridZero]
  · intro i ih b sb t bt
    have ik := (apTyped fs.1 sb).1
    have im : E i.val m := by
      rcases (sk _).mp ik with u|u
      · exact z.transNat nm _ u _ (NN.nextGt i)
      · rw [← u]; exact NN.nextGt i
    obtain ⟨j,a,c,r,sj,ia,jc,ri,ar⟩ := step i.val im
    obtain rfl := h.zf.unique sj i.step
    obtain rfl := apUnique fs jc sb
    obtain ⟨u,au,_⟩ := matchExists h ar.1
    obtain ⟨w,rw',_⟩ := matchExists h ar.2.1
    let U : Money h.zf := ⟨u,au.2.1⟩
    let W : Money h.zf := ⟨w,rw'.2.1⟩
    have t' : t = U + W := Mass.ext (z.plusUnique ((matchPlus h au rw' bt).mp ar) (Mass.sum _ _))
    have wi : W ≤ 1 := (matchOrder h rw' (matchOne h Mass.isOne)).mp ri
    have one : grid h 0 1 = 1 := by simpa only [denomZero] using gridUnit h 0
    rw [t',← NN.addOne,gridAdd,one]
    exact add_le_add (ih _ ia U au) wi

theorem lowerUnit (h : d.Inputs K) {X n f r : M} (pl : d.prob X L)
    (nn : d.N n) (lo : d.lower X L f n r) : le r d.I := by
  obtain ⟨nr,m,k,s,v,im,sk,fs,sz,sv,st,off⟩ := lo
  let N : NatI h.zf := ⟨n,nn⟩
  have nm := (apTyped h.unitCode.1.1.1 im).2
  have nv := (apTyped fs.1 sv).2
  obtain ⟨a,fa⟩ := realize h nv
  have bd := partialBound h nm sk fs sz sv (fun i ei => by
    obtain ⟨j,b,c,t,sj,ib,jc,⟨q,_,qt⟩,add⟩ := st i ei
    have ti := lawMono h (allNamed h.zf X) ((zf842 h.zf).fullField X)
      pl.1 qt pl.2 (apTyped pl.1.1.1 qt).1
    exact ⟨j,b,c,t,sj,ib,jc,ti,add⟩) a ((matchIff h).mpr ⟨nv,a.ok,fa⟩)
  have dm : (⟨m,nm⟩ : NatI h.zf) = Dn h N := (valueAt h.zf _ im).symm
  rw [dm] at bd
  obtain ⟨b,fb⟩ := realize h nr
  have rb : matchCut d r b.val := (matchIff h).mpr ⟨nr,b.ok,fb⟩
  apply (matchOrder h rb (matchOne h Mass.isOne)).mpr
  change b ≤ 1
  apply fitsLe h fb
  intro i
  apply (lowMono h nr (show i ≤ N+i from le_add_of_nonneg_left (NN.nonneg _))).trans
  unfold low
  rw [valueAt h.zf nr.1 (k := dig h.zf nv.1 i)
    (off _ _ _ (addVal h.zf N i) (digitAt h.zf nv.1 i)),← dividedGrid]
  apply (Mass.divMono (denomPos h N) ((fa i).1.trans bd)).trans
  rw [dividedGrid,add_zero,gridUnit]

theorem unitBound (h : d.Inputs K) (hl : d.fair L) (H v : M) (_e : d.event H)
    (r : d.row L K H v) : le v d.I := by
  obtain ⟨_,_,_,_,_,least⟩ := r
  exact least _ h.unitCode.1 (fun _ ⟨_,nn,lo⟩ => lowerUnit h hl.1 nn lo)
end
end IU841.Link
