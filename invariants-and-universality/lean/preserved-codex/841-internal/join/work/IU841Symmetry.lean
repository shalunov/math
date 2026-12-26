import IU841Finite
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

variable {P f g m r L : M}
open IU842 (allY)


def FairMass (h : d.Inputs K) (P m : M) :=
  ∀ i : NatI h.zf, ∀ x a, IU842.cyl P i.val x a →
    IU842.mass (zf842 h.zf) m a = grid h i 1

theorem push (h : d.ZF) {X Y : M} (lm : IU842.law d.z d.w (allY X) m)
    (fr : fn (el X) (el Y) r) :
    ∃ n, IU842.law d.z d.w (allY Y) n ∧ transported r m n (allY Y) := by
  have z := zf842 h
  refine mapLaw h (z.fullField X) (allNamed h Y) fr ?_ (fun _ x => (z.empty _ x).elim) lm
  intro a _
  obtain ⟨u,iu⟩ := z.inverseExists (fn842.mpr fr) a
  exact ⟨u,iu,invInside fr iu⟩

theorem pushMass (h : d.ZF) {X Y n a u : M}
    (lm : IU842.law d.z d.w (allY X) m) (ln : IU842.law d.z d.w (allY Y) n)
    (tr : transported r m n (allY Y)) (ay : sub a Y) (iv : IU842.inverseImage r a u) :
    IU842.mass (zf842 h) m u = IU842.mass (zf842 h) n a :=
  Mass.ext ((zf842 h).valMass lm ((tr _ _ _ ay iv).mp ((zf842 h).atMass ln ay)))

theorem fairMass (h : d.Inputs K) (hl : d.fair L) (c : Chart d P f g) {t : M}
    (cl : Coupled d (allY d.C) L t) (tr : transported f t m (allY P))
    (lm : IU842.law d.z d.w (allY P) m) : FairMass h P m := by
  intro i x a ca
  have z := zf842 h.zf
  obtain ⟨b,bi,bx⟩ := z.trace x i.val
  have bp := (c.space _).mpr (bi.trans (z.natSub i.nat))
  obtain ⟨y,⟨yc,by'⟩,_⟩ := c.toGraph.2 b bp
  have cy := (c.reverse _ _).mp by'
  obtain ⟨s,fs,sy⟩ := wordPrefix h yc i.nat
  obtain ⟨u,v,su,uv,ep⟩ := hl.2 _ s i.nat fs
  have inv : IU842.inverseImage f a u := by
    intro w
    rw [eDef w u,su w]
    constructor
    · rintro ⟨wc,sw⟩
      obtain ⟨l,⟨lp,wl⟩,_⟩ := c.toSubset.2 _ wc
      have bl : IU842.agrees i.val b l :=
        (agree h cy ((c.forward _ _).mp wl) i.nat).mp ((prefixAgrees h yc fs sy wc).mp sw)
      exact ⟨_,wl,(ca _).mpr ⟨lp,bx.symm.trans bl⟩⟩
    · rintro ⟨l,wl,la⟩
      have cw := (c.forward _ _).mp wl
      exact ⟨cw.2.1,(prefixAgrees h yc fs sy cw.2.1).mpr
        ((agree h cy cw i.nat).mpr (bx.trans ((ca _).mp la).2))⟩
  have ap' : sub a P := fun _ e => ((ca _).mp e).1
  exact Mass.ext (z.valMass lm ((tr _ _ _ ap' inv).mpr (cl.forward h uv (epsMatch h i ep))))

theorem fairUnique (h : d.Inputs K) (space : spec P (fun x => sub x d.w))
    {n : M} (lm : IU842.law d.z d.w (allY P) m) (ln : IU842.law d.z d.w (allY P) n)
    (fm' : FairMass h P m) (fn' : FairMass h P n) : m = n := by
  have z := zf842 h.zf
  apply z.cylDetermine (ad842 h.zf h.ad) space lm ln
  intro i x a u v ni ca au av
  rw [← z.valMass lm au,← z.valMass ln av,fm' ⟨i,ni⟩ x a ca,fn' ⟨i,ni⟩ x a ca]

def flips (d : Data M) (j t : M) :=
  ∀ x y, ap t x y → ∀ k, d.N k →
    (E k y ↔ ((k = j ∧ ¬ E k x) ∨ (k ≠ j ∧ E k x)))

theorem flipExists (h : d.ZF) (space : spec P (fun x => sub x d.w)) (j : M) :
    ∃ t, fn (el P) (el P) t ∧ flips d j t := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h
  let R (x k : M) := (k = j ∧ ¬ IU842.e k x) ∨ (k ≠ j ∧ IU842.e k x)
  let B (x y : M) := ∀ k, IU842.e k y ↔ IU842.e k d.w ∧ R x k
  obtain ⟨t,ft,et⟩ := z.assign P B (by fm) (el P) (by
    intro x _
    obtain ⟨y,ey⟩ := z.sep d.w (R x) (by fm)
    exact ⟨y,ey,fun _ u => h.unique u ey⟩)
    (fun _ y _ e => (space y).mpr (fun _ a => ((e _).mp a).1))
  exact ⟨t,fn842.mp ft,fun _ _ xy k nk =>
    (((et _ _).mp xy).2 k).trans (and_iff_right nk)⟩

theorem flipInvariant (h : d.Inputs K) (space : spec P (fun x => sub x d.w))
    (lm : IU842.law d.z d.w (allY P) m) (fm' : FairMass h P m)
    {j t : M} (ft : fn (el P) (el P) t) (flip : flips d j t) :
    transported t m m (allY P) := by
  have z := zf842 h.zf
  obtain ⟨n,ln,tr⟩ := push h.zf lm ft
  suffices n = m by exact this ▸ tr
  apply fairUnique h space ln lm _ fm'
  intro i x a ca
  obtain ⟨b,bi,bx⟩ := z.trace x i.val
  obtain ⟨y,⟨_,by'⟩,_⟩ := ft.2 b ((space _).mpr (bi.trans (z.natSub i.nat)))
  obtain ⟨u,cu⟩ := z.cylExists P i.val y
  have inv : IU842.inverseImage t a u := by
    intro w
    have iff (v : M) (wv : ap t w v) : IU842.agrees i.val y w ↔ IU842.agrees i.val x v := by
      have hbit (k : M) (ki : E k i.val) : (E k y ↔ E k w) ↔ (E k x ↔ E k v) := by
        have nk := natSub h.zf i.nat _ ki
        rw [flip b y by' k nk,flip w v wv k nk,← (show E k b ↔ E k x from bx k ki)]
        by_cases kj : k = j <;> simp [kj]
        tauto
      exact ⟨fun p k ki => (hbit k ki).mp (p k ki),fun p k ki => (hbit k ki).mpr (p k ki)⟩
    constructor
    · intro wu
      obtain ⟨wp,yw⟩ := (cu _).mp wu
      obtain ⟨v,⟨vp,wv⟩,_⟩ := ft.2 _ wp
      exact ⟨v,wv,(ca _).mpr ⟨vp,(iff v wv).mp yw⟩⟩
    · rintro ⟨v,wv,va⟩
      exact (cu _).mpr ⟨(apTyped ft.1 wv).1,(iff v wv).mpr ((ca _).mp va).2⟩
  have ax : sub a P := fun _ e => ((ca _).mp e).1
  exact (pushMass h.zf lm ln tr ax inv).symm.trans (fm' i _ _ cu)
end
end IU841.Link
