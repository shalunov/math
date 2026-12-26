import IU841RowBound
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

variable {L : M}

theorem lowerEmpty (h : d.Inputs K) {n X f r : M} (nn : d.N n)
    (l : d.law (IU842.allY X) L) (fz : ∀ x y, ap f x y → y = d.O)
    (lo : d.lower X L f n r) : le r d.O := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨nr,m,k,s,v,im,sk,fs,sz,sv,st,off⟩ := lo
  have nm := (apTyped h.unitCode.1.1.1 im).2
  have e := (zf842 h.zf).induct (fun i => ∀ a, IU842.G s i a → a = d.O)
    (by fm) (fun _ u => apUnique fs u sz) (by
      intro i j _ sj ih c jc
      have jk := (apTyped fs.1 jc).1
      have im' : E i m := by
        have ij : E i j := (sj _).mpr (.inr rfl)
        rcases (sk _).mp jk with jm|rfl
        · exact h.zf.transitiveNat _ nm _ jm _ ij
        · exact ij
      obtain ⟨j',a,b,t,sj',ia,jb,⟨q,hq,qt⟩,add⟩ := st i im'
      obtain rfl := h.zf.unique sj' sj
      obtain rfl := apUnique fs jb jc
      have eq := h.zf.ext q d.z (fun x => by
        refine ⟨fun u => ?_,fun z => ((h.zf.empty _).mp z).elim⟩
        obtain ⟨_,y,w,xy,nw,iw⟩ := (hq x).mp u
        rw [fz _ _ xy] at nw
        rw [apUnique h.zero.1 nw (h.zeroDigits _ nn)] at iw
        exact ((h.zf.empty _).mp iw).elim)
      subst q
      rw [apUnique l.1 qt l.2.1,ih _ ia] at add
      exact plusUnique h add (plusZero h h.zero)) m nm _ sv
  subst v
  let N : NatI h.zf := ⟨n,nn⟩
  obtain ⟨b,fb⟩ := realize h nr
  have rb : matchCut d r b.val := (matchIff h).mpr ⟨nr,b.ok,fb⟩
  apply (matchOrder h rb (matchZero h)).mpr
  change b ≤ 0
  apply fitsLe h fb
  intro i
  apply (lowMono h nr (show i ≤ N+i from le_add_of_nonneg_left (NN.nonneg _))).trans
  unfold low
  rw [valueAt h.zf nr.1 (k := 0)
    (off _ _ _ (addVal h.zf N i) (h.zeroDigits _ i.nat)),gridZero]

theorem colZero (h : d.Inputs K) (hl : d.fair L) (A : M) (la : d.finite A)
    (B : M) (_eb : d.event B) (null : ∀ y, E y d.Y → d.Null L (fun x => ap B x y)) :
    d.col L A B d.O := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  obtain ⟨f,hf,ef⟩ := collect h.zf d.Y d.num (fun _ v => v = d.O)
    (fun _ hv => Form.equal hv (Form.param _))
    (fun _ _ => ⟨d.O,rfl,fun _ t => t⟩) (fun _ _ _ t => t.symm ▸ h.zero)
  refine ⟨f,hf,?_,h.zero,fun _ ⟨_,nn,lo⟩ =>
    lowerEmpty h nn la (fun _ _ u => ((ef _ _).mp u).2) lo,fun _ nw _ => zeroLower h nw⟩
  intro y v yy
  obtain ⟨c,cz,nc⟩ := null y yy
  obtain ⟨b,hb⟩ := z.sep c (fun x => IU842.G B x y) (by fm)
  have e : spec b (fun x => ap B x y) :=
    fun _ => (hb _).trans ⟨And.right,fun t => ⟨nc _ t,t⟩⟩
  have bz := subNull h hl.1.1 cz (show sub b c from fun _ t => ((hb _).mp t).1)
  constructor
  · intro u
    rw [((ef _ _).mp u).2]
    exact ⟨b,e,bz⟩
  · rintro ⟨a,ha,av⟩
    obtain rfl := h.zf.unique ha e
    exact (ef _ _).mpr ⟨yy,apUnique hl.1.1.1 av bz⟩
end
end IU841.Link
