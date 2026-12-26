import IU841Dirac
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

variable {m f : M}

theorem epsMatch (h : d.Inputs K) (i : NatI h.zf) (hx : d.eps i.val x) :
    matchCut d x (grid h i 1).val := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨a,fa⟩ := realize h hx.1
  have one : dig h.zf hx.1.1 i = 1 := NN.ext
    ((apUnique hx.1.1 (digitAt h.zf hx.1.1 i) hx.2.1).trans (oneVal h.zf).symm)
  have base : low h hx.1.1 i = grid h i 1 := by unfold low; rw [one]
  have bound : a ≤ low h hx.1.1 i := by
    apply fitsLe h fa
    obtain ⟨p,fp,ep⟩ := trackedLow h hx.1.1
    intro k
    rcases le_total k i with le|le
    · exact lowMono h hx.1 le
    · refine internalTail h.zf (fun j => low h hx.1.1 j ≤ low h hx.1.1 i)
        (fun n => ∀ b, IU842.G p n b → IU842.sub b (low h hx.1.1 i).val) (by fm)
        (fun j => ⟨fun t _ nb => ?_,fun t => t _ (ep j)⟩) i le_rfl ?_ k le
      · exact fp.unique (ep j) nb j.nat ▸
          (show IU842.sub (low h hx.1.1 j).val (low h hx.1.1 i).val from t)
      · intro j ij u
        unfold low at u ⊢
        rw [(roundStep h hx.1.1 j).mp (hx.2.2 _ j.nat ij),gridStep]
        exact u
  have eq := (le_antisymm bound (fa i).1).trans base
  exact (matchIff h).mpr ⟨hx.1,(grid h i 1).ok,eq ▸ fa⟩

theorem cutMassAt (h : d.Inputs K) {D : M → Prop} {L a v : M}
    (c : Coupled d D L m) (lm : IU842.law d.z d.w D m) (av : ap L a v) :
    matchCut d v (IU842.mass (zf842 h.zf) m a).val :=
  c.matchAt av ((zf842 h.zf).atMass lm (apTyped c.code.1 av).1)

theorem unionSubadd (h : d.ZF) {X a b c : M}
    (lm : IU842.law d.z d.w (IU842.allY X) m) (ax : sub a X) (bx : sub b X)
    (un : ∀ t, E t c ↔ E t a ∨ E t b) :
    IU842.mass (zf842 h) m c ≤ IU842.mass (zf842 h) m a + IU842.mass (zf842 h) m b := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h
  obtain ⟨u,hu⟩ := z.sep a (fun x => IU842.e x b) (by fm)
  rw [← z.massMod lm ax bx un hu]
  exact le_add_of_nonneg_right (Mass.nn _)

theorem boundInternal (h : d.Inputs K) {g : M}
    (lm : IU842.law d.z d.w (IU842.allY d.C) m)
    (hg : IU842.fn g (IU842.N d.w) (IU842.allY d.C)) (n : NatI h.zf)
    (P : NatI h.zf → Prop) (eq : ∀ i, P i ↔
      ∀ a, ap g i.val a → IU842.mass (zf842 h.zf) m a + grid h (n+i) 1 ≤ grid h n 1)
    (zero : P 0) (next : ∀ i, P i → P i.next) : ∀ i, P i := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  let R (i : M) := ∀ a u j b v, IU842.G g i a → IU842.G m a u →
    IU842.nsum d.z d.w n.val i j → gridCode d j d.o b →
    IU842.plus d.z d.w u b v → IU842.sub v (grid h n 1).val
  refine internalInd h.zf P R (by fm) ?_ zero next
  intro i
  rw [eq]
  have gc (v : M) : gridCode d (n+i).val d.o v ↔ v = (grid h (n+i) 1).val := by
    rw [← oneVal h.zf]
    exact gridCodeIff h _ _ _
  constructor
  · intro u a r j b v ia ar ij bj rv
    rw [z.sumUnique ij (NN.add n i)] at bj
    obtain rfl := (gc b).mp bj
    rw [← z.valMass lm ar] at rv
    rw [z.plusUnique rv (Mass.sum (IU842.mass z m a) (grid h (n+i) 1))]
    exact u a ia
  · intro u a ia
    exact u a _ _ _ _ ia (z.atMass lm (hg.typed ia).2) (NN.add n i)
      ((gc _).mpr rfl) (Mass.sum (IU842.mass z m a) (grid h (n+i) 1))

theorem geometricCut (h : d.Inputs K) {u : M}
    (lm : IU842.law d.z d.w (IU842.allY d.C) m)
    (ff : IU842.fn f (IU842.N d.w) (IU842.allY d.C)) (n : NatI h.zf)
    (un : IU842.unionSeq d.w f u)
    (lo : ∀ i : NatI h.zf, ∀ a, ap f i.val a →
      IU842.mass (zf842 h.zf) m a ≤ grid h (n+i).next 1) :
    IU842.mass (zf842 h.zf) m u ≤ grid h n 1 := by
  have z := zf842 h.zf
  obtain ⟨g,hg,eg⟩ := z.prefixes (z.fullField d.C) lm.1 lm.2.1 ff
  have bd : ∀ i : NatI h.zf, ∀ a, ap g i.val a →
      IU842.mass z m a + grid h (n+i) 1 ≤ grid h n 1 := by
    refine boundInternal h lm hg n _ (fun _ => Iff.rfl) ?_ ?_
    · intro a ga
      obtain rfl := z.prefixUnique ((eg _ _).mp ga).2 (z.prefixZero f)
      rw [z.massZero lm,zero_add,add_zero]
    · intro i ih a ga
      obtain ⟨b,ib⟩ := hg.val i.nat
      obtain ⟨c,ic⟩ := ff.val i.nat
      obtain ⟨t,_,et⟩ := z.fieldUnion (z.fullField d.C) (hg.typed ib).2 (ff.typed ic).2
      have eq := z.prefixUnique ((eg _ _).mp ga).2
        (IU842.ZF.prefixNext ff i.step ((eg _ _).mp ib).2 ic et)
      subst a
      rw [NN.addNext]
      have lt := (unionSubadd h.zf lm (hg.typed ib).2 (ff.typed ic).2 et).trans
        (add_le_add le_rfl (lo i _ ic))
      refine (add_le_add lt le_rfl).trans ?_
      rw [add_assoc,← gridAdd,gridStep]
      exact ih b ib
  have uu : IU842.unionSeq d.w g u := by
    intro t
    rw [un t]
    constructor
    · rintro ⟨i,a,hi,ia,ta⟩
      obtain ⟨j,hj,sj⟩ := z.next hi
      obtain ⟨b,jb⟩ := hg.val hj
      exact ⟨_,_,hj,jb,(((eg _ _).mp jb).2 _).mpr ⟨i,a,(sj _).mpr (.inr rfl),ia,ta⟩⟩
    · rintro ⟨i,a,_,ia,ta⟩
      obtain ⟨j,b,_,jb,tb⟩ := (((eg _ _).mp ia).2 t).mp ta
      exact ⟨j,b,(ff.typed jb).1,jb,tb⟩
  have gr : IU842.growing g := by
    intro i j a b ij ia jb t ta
    obtain ⟨k,l,ki,kl,tl⟩ := (((eg _ _).mp ia).2 t).mp ta
    exact (((eg _ _).mp jb).2 t).mpr
      ⟨k,l,z.transNat (hg.typed jb).1 i ij k ki,kl,tl⟩
  have uc : IU842.sub u d.C := by
    intro x xu
    obtain ⟨_,_,_,ia,xa⟩ := (un _).mp xu
    exact (ff.typed ia).2 x xa
  exact z.limitLe lm hg uu gr uc fun i b ib =>
    (le_add_of_nonneg_right (Mass.nn _)).trans (bd ⟨i,(hg.typed ib).1⟩ b ib)

end
end IU841.Link
