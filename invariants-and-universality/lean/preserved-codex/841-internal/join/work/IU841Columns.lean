import IU841Average
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}

variable {J A B t : M} {a' b' r' : Money h.zf}

theorem measureGap (mx : matchCut d x a'.val) (my : matchCut d y b'.val)
    (mt : matchCut d t r'.val) : d.within x y t ↔ a' ≤ b' ∧ b' ≤ a'+r' := by
  constructor
  · rintro ⟨w,add,lt⟩
    obtain ⟨u,fu⟩ := realize h add.2.1
    have mw : matchCut d w u.val := (matchIff h).mpr ⟨add.2.1,u.ok,fu⟩
    have eq : b' = a'+u :=
      Mass.ext ((zf842 h.zf).plusUnique ((matchPlus h mx mw my).mp add) (Mass.sum _ _))
    rw [eq]
    exact ⟨le_add_of_nonneg_right (Mass.nn _),add_le_add le_rfl ((matchOrder h mw mt).mp lt)⟩
  · rintro ⟨ab,le⟩
    obtain ⟨w,e⟩ := cashSub h.zf a' b' ab
    obtain ⟨c,mc,_⟩ := matchBack h w.ok
    rw [← e] at le my
    exact ⟨c,(matchPlus h mx mc my).mpr (Mass.sum _ _),
      (matchOrder h mc mt).mpr (show w ≤ r' from le_of_add_le_add_left le)⟩

theorem integralLawGap (h : d.Inputs K) (l : d.law (allY X) L) (j : d.law (allY X) J)
    (nt : d.num t) (bound : ∀ a x y, ap L a x → ap J a y → d.within x y t)
    {R : M → M → Prop} (il : d.integral X L R x) (ij : d.integral X J R y) :
    d.within x y t := by
  obtain ⟨f,ff,ef,vx⟩ := il
  obtain ⟨g,fg,eg,vy⟩ := ij
  have same := graphExt h.zf ff.1 fg.1 (fun p q =>
    ⟨fun pq => (eg p q (apTyped ff.1 pq).1).mpr ((ef _ _ (apTyped ff.1 pq).1).mp pq),
      fun pq => (ef p q (apTyped fg.1 pq).1).mpr ((eg _ _ (apTyped fg.1 pq).1).mp pq)⟩)
  subst g
  obtain ⟨a,fa⟩ := realize h vx.1
  obtain ⟨b,fb⟩ := realize h vy.1
  obtain ⟨r,fr⟩ := realize h nt
  have mx : matchCut d x a.val := (matchIff h).mpr ⟨vx.1,a.ok,fa⟩
  have my : matchCut d y b.val := (matchIff h).mpr ⟨vy.1,b.ok,fb⟩
  have mt : matchCut d t r.val := (matchIff h).mpr ⟨nt,r.ok,fr⟩
  have gap {n : NatI h.zf} {u w : NatI h.zf → Money h.zf}
      (p : Layers h X L f n u) (q : Layers h X J f n w) (i : NatI h.zf) :
      u i ≤ w i ∧ w i ≤ u i + r := by
    obtain ⟨_,⟨c,ec,cx⟩,mu⟩ := p.value i
    obtain ⟨_,⟨d',ed,dy⟩,mw⟩ := q.value i
    obtain rfl := h.zf.unique ed ec
    exact (measureGap (h := h) mu mw mt).mp (bound _ _ _ cx dy)
  apply (measureGap (h := h) mx my mt).mpr
  constructor
  · apply valueLe h l vx mx
    intro n u v p s
    obtain ⟨w,q⟩ := layers h j f n
    obtain ⟨z,t⟩ := sumsExist h.zf q.trace
    exact (Mass.divMono (denomPos h n) (sumLe s t (Dn h n)
      (fun i _ => (gap p q i).1))).trans (approxLe q t vy my)
  · apply valueLe h j vy my
    intro n w z q t
    obtain ⟨u,p⟩ := layers h l f n
    obtain ⟨v,s⟩ := sumsExist h.zf p.trace
    obtain ⟨c,sc⟩ := sumsExist h.zf (trackedConst h.zf r)
    have be := Mass.divMono (denomPos h n) (sumLe t (sumsAdd (h := h) s sc)
      (Dn h n) (fun i _ => (gap p q i).2))
    rw [Mass.divAdd] at be
    exact be.trans (add_le_add (approxLe p s vx mx) (averageConst (h := h) sc n).le)

theorem colInterval (h : d.Inputs K) (L A B : M) (la : d.finite A) (pb : d.prob d.Y B)
    (sub : below A B) (s t : M) (as' : ap A d.Y s) (sum : d.plus s t d.I)
    (G : M) (_ : d.event G) (x y : M) (rx : d.col L A G x) (ry : d.col L B G y) :
    d.within x y t :=
  integralLawGap h la pb.1 sum.2.1 (fun _ _ _ ax by' =>
    Data.massInterval (regularity h) (finiteOps h) (addition h) la pb sub as' sum ax by') rx ry
end
end IU841.Link
