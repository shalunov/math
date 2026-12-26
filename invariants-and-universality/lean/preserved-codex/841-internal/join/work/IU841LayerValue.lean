import IU841Layers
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


theorem shiftDetermined (h : d.Inputs K) (n : NatI h.zf) {t x y : M}
    (nt : d.num t) (nx : d.num x) (ny : d.num y)
    (sx : ∀ i j b, d.na n.val i j → ap t i b → ap x j b)
    (sy : ∀ i j b, d.na n.val i j → ap t i b → ap y j b) : x = y := by
  obtain ⟨a,fa⟩ := realize h nx
  obtain ⟨b,fb⟩ := realize h ny
  have eq (i : NatI h.zf) : low h nx.1 (n+i) = low h ny.1 (n+i) := by
    have g := digitAt h.zf nt.1 i
    unfold low
    rw [valueAt h.zf nx.1 (k := dig h.zf nt.1 i) (sx _ _ _ (addVal h.zf n i) g),
      valueAt h.zf ny.1 (k := dig h.zf nt.1 i) (sy _ _ _ (addVal h.zf n i) g)]
  have e : a = b := le_antisymm (fitsLe h fa fun i =>
    (lowMono h nx (show i ≤ n+i from le_add_of_nonneg_left (NN.nonneg _))).trans
      ((eq i).le.trans (fb _).1)) (fitsLe h fb fun i =>
    (lowMono h ny (show i ≤ n+i from le_add_of_nonneg_left (NN.nonneg _))).trans
      ((eq i).ge.trans (fa _).1))
  subst b
  exact graphUnique h fa fb

theorem lowerValue (p : Layers h X L f n u) (q : Sums h.zf u v)
    (l : d.law (allY X) L) (lo : d.lower X L f n.val r) :
    matchCut d r (approx h n v).val := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  obtain ⟨nr,m,k,s,b,nm,sk,fs,sz,mb,st,off⟩ := lo
  obtain ⟨a,ca⟩ := toCuts h (IU842.named.ofSet k) fs
  obtain ⟨t,ft,et⟩ := q.tr
  have nm' := (apTyped h.unitCode.1.1.1 nm).2
  have go := z.induct (fun i => ∀ x y, IU842.G a i x → IU842.G t i y → x = y)
    (by fm) (by
      intro x y ax ty
      have t0 := et 0
      rw [q.zero] at t0
      exact (apUnique ca.cut ax (ca.forward h sz (matchZero h))).trans
        (ft.unique t0 ty (0 : NatI h.zf).nat)) (by
      intro i j ni sj ih x y ax ty
      let I : NatI h.zf := ⟨i,ni⟩
      have im : E i m := by
        rcases (sk _).mp (apTyped ca.cut.1 ax).1 with e|e
        · exact z.transNat nm' _ e _ ((sj _).mpr (.inr rfl))
        · rw [← e]; exact (sj _).mpr (.inr rfl)
      obtain ⟨j',b',c,r',sj',ib,jc,read,add⟩ := st i im
      have e := h.zf.unique sj' sj
      subst j'
      obtain ⟨w,iw⟩ := (fn842.mpr ca.cut).val (apTyped fs.1 ib).1
      have pw := (matchPlus h (ca.matchAt ib iw) (p.eval l I read) (ca.matchAt jc ax)).mp add
      rw [ih _ _ iw (et I)] at pw
      have jn := h.zf.unique sj I.step
      subst j
      rw [ft.unique ty (et I.next) I.next.nat,q.next]
      exact z.plusUnique pw (Mass.sum _ _)) m nm'
  have dm := apUnique h.unitCode.1.1 nm (digitAt h.zf h.unitCode.1.1 n)
  have tv : ap t m (v (Dn h n)).val := by rw [dm]; exact et _
  obtain ⟨w,mw⟩ := (fn842.mpr ca.cut).val (apTyped fs.1 mb).1
  have m' := ca.matchAt mb mw
  rw [go _ _ mw tv] at m'
  obtain ⟨y,my,_⟩ := matchBack h (approx h n v).ok
  have eq := shiftDetermined h n (apTyped fs.1 mb).2 nr ((matchIff h).mp my).choose
    off (divShift h n _ m' my)
  exact eq.symm ▸ my

def Value (d : Data M) (X L f r : M) :=
  d.supV (fun a => ∃ n, d.N n ∧ d.lower X L f n a) r

theorem approxLe (p : Layers h X L f n u) (q : Sums h.zf u v)
    (val : Value d X L f r) {a : Money h.zf} (ma : matchCut d r a.val) :
    approx h n v ≤ a := by
  obtain ⟨x,mx,_⟩ := matchBack h (approx h n v).ok
  exact (matchOrder h mx ma).mp (val.2.1 x ⟨_,n.nat,lowerAt p q mx⟩)

theorem valueLe (h : d.Inputs K) (l : d.law (allY X) L)
    (val : Value d X L f r) {a b : Money h.zf} (ma : matchCut d r a.val)
    (upper : ∀ (n : NatI h.zf) (u v : NatI h.zf → Money h.zf),
      Layers h X L f n u → Sums h.zf u v → approx h n v ≤ b) : a ≤ b := by
  obtain ⟨x,mx,_⟩ := matchBack h b.ok
  apply (matchOrder h ma mx).mp
  apply val.2.2 _ ((matchIff h).mp mx).choose
  rintro y ⟨i,ni,lo⟩
  obtain ⟨u,p⟩ := layers h l f ⟨i,ni⟩
  obtain ⟨v,q⟩ := sumsExist h.zf p.trace
  exact (matchOrder h (lowerValue p q l lo) mx).mpr (upper _ _ _ p q)
end
end IU841.Link
