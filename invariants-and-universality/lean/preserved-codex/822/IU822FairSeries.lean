import IU822FairChoice
import IU822FairGrid

/-! Error estimate for open approximations of an internal sequence.
Finite initial unions are bounded by the telescoping budget. Each coded
clopen inside the open union is covered by one such finite initial union. -/
namespace IU822Internal.Fair
open FirstOrder FirstOrder.Language Code DiagProb Budget
universe u
variable {M : Type u} [L.Structure M]

namespace ErrorSeries

def spentAt (J d i : M) : Prop :=
  ∃ X j m, initPart J i X ∧ openCantor X ∧ succ i j ∧ mul d j m ∧ cap X i m

theorem dspentAt {α : Type} (J d i : α) :
    Expressible (M := M) (fun v => spentAt (v J) (v d) (v i)) :=
  dex (dex (dex (dand
    (dinitPart (.inl (.inl (.inl J))) (.inl (.inl (.inl i))) (.inl (.inl (.inr ()))))
    (dand (dopenCantor (.inl (.inl (.inr ()))))
      (dand (dsucc (.inl (.inl (.inl i))) (.inl (.inr ())))
        (dand (dmul (.inl (.inl (.inl d))) (.inl (.inr ())) (.inr ()))
          (dcap (.inl (.inl (.inr ()))) (.inl (.inl (.inl i))) (.inr ()))))))))

theorem spent_iff {h : M ⊨ zf} {d : Num h} (hd : 0 < d) (J : M) (i : Num h) :
    spentAt J d.val i.val ↔
      ∃ X, initPart J i.val X ∧ openCantor X ∧ capQ X (Q.spent hd i) := by
  constructor
  · rintro ⟨X, j, m, hx, ho, hj, hm, hc⟩
    have ej := zf_succ_unique h hj i.is_next
    subst j
    have em := zf_mul_unique h hm (d.muls i.next)
    subst m
    exact ⟨X, hx, ho, hc⟩
  · rintro ⟨X, hx, ho, hc⟩
    exact ⟨X, i.next.val, (d * i.next).val, hx, ho, i.is_next, d.muls i.next, hc⟩

theorem finite_bound (h : M ⊨ zf)
    (hcap : ∀ U V W, openCantor U → openCantor V → union2 U V W →
      ∀ x y : Q h, capQ U x → capQ V y → capQ W (x + y))
    (h0 : ∀ o, zero o → capQ o (0 : Q h))
    {d : Num h} (hd : 0 < d) {J T : M} (hj : sequenceIn J T)
    (hopen : ∀ i E, nat i → app J i E → openCantor E)
    (hfee : ∀ (i : Num h) E, app J i.val E → capQ E (Q.fee hd i)) :
    ∀ i : Num h, ∃ X, initPart J i.val X ∧ openCantor X ∧ capQ X (Q.spent hd i) := by
  have hdef : (Set.univ : Set M).Definable₁ L {i | spentAt J d.val i} :=
    parameters (M := M) (n := 2) (k := 1)
      (dspentAt (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![J,d.val]
  intro i
  refine (spent_iff hd J i).mp (zf_induction h hdef ?_ ?_ i.val i.ok)
  · intro o ho
    have e := zf_zero_unique h ho (Num.is_zero h)
    subst o
    exact (spent_iff hd J 0).mpr ⟨_, init_empty J ho, empty_open ho,
      (h0 _ ho).increase (Q.spent_zero hd).2⟩
  · intro a b ha ih hab
    let n : Num h := ⟨a, ha⟩
    obtain ⟨X, hx, hxo, hxc⟩ := (spent_iff hd J n).mp ih
    obtain ⟨Y, hy⟩ := MeasureLimits.read hj ha
    have hyo := hopen a Y ha hy
    obtain ⟨W, _, hun⟩ := union_borel_exists h (hxo.borel h) (hyo.borel h)
    have hc := (hcap X Y W hxo hyo hun _ _ hxc (hfee n Y hy)).increase (Q.spent_step hd n)
    have he := zf_succ_unique h hab n.is_next
    subst b
    exact (spent_iff hd J n.next).mpr ⟨W, portion.step hj n.is_next hx hy hun,
      open_union hxo hyo hun, hc⟩

theorem union_bound (h : M ⊨ zf) {d : Num h} (hd : 0 < d) {J T E : M}
    (hj : sequenceIn J T) (hopen : ∀ i U, nat i → app J i U → openCantor U)
    (hun : unionOf J E)
    (hfin : ∀ i : Num h, ∃ X, initPart J i.val X ∧ openCantor X ∧ capQ X (Q.spent hd i)) :
    capQ E (⟨1, d, hd⟩ : Q h) := by
  apply cap_iff.mpr
  intro C x hx hs
  obtain ⟨_, hban⟩ := hx.coded
  obtain ⟨n, hn, hcov⟩ := compact h hban.2.1 hj hopen (fun r hr => (hun r).mp (hs r hr))
  let i : Num h := ⟨n, hn⟩
  obtain ⟨X, hX, _, hbound⟩ := hfin i
  have hcx : sub C X := fun r hr => (hX r).mpr (hcov r hr)
  exact le_trans (cap_iff.mp hbound C x hx hcx) (Q.spent_le hd i)

end ErrorSeries

theorem ad_open_error (h : M ⊨ zf) (had : internalAD M)
    (hcap : ∀ U V W, openCantor U → openCantor V → union2 U V W →
      ∀ x y : Q h, capQ U x → capQ V y → capQ W (x + y))
    (h0 : ∀ o, zero o → capQ o (0 : Q h))
    {F D : M} (hf : sequenceIn F D) (hr : ∀ i X, nat i → app F i X → regular X)
    {e : Q h} (he : 0 < e) :
    ∃ G Z E, sequenceIn G Z ∧ openCantor E ∧ capQ E e ∧
      (∀ i, nat i → ∀ U, app G i U → openCantor U) ∧
      ∀ i X U, nat i → app F i X → app G i U →
        sub X U ∧ ∀ r, mem r U → ¬mem r X → mem r E := by
  obtain ⟨d, hd, hde⟩ := Q.recip_small he
  obtain ⟨G, Z, J, T, hg, hj, happ⟩ := ad_approx_seq h had hf hr hd
  have hjoin (i : Num h) (Y : M) (hy : app J i.val Y) :
      openCantor Y ∧ capQ Y (Q.fee hd i) := by
    obtain ⟨X, hx⟩ := MeasureLimits.read hf i.ok
    obtain ⟨U, hu⟩ := MeasureLimits.read hg i.ok
    have ha := happ i X U Y hx hu hy
    exact ⟨ha.2.1, ha.2.2.2.2⟩
  have hopen (i Y : M) (hi : nat i) (hy : app J i Y) : openCantor Y :=
    (hjoin ⟨i, hi⟩ Y hy).1
  obtain ⟨E, hun, heo⟩ := union_open_exists h hj hopen
  have hfin := ErrorSeries.finite_bound h hcap h0 hd hj hopen (fun i Y hy => (hjoin i Y hy).2)
  have hbound := ErrorSeries.union_bound h hd hj hopen hun hfin
  refine ⟨G, Z, E, hg, heo, hbound.increase hde.le, ?_, ?_⟩
  · intro i hi U hu
    obtain ⟨X, hx⟩ := MeasureLimits.read hf hi
    obtain ⟨Y, hy⟩ := MeasureLimits.read hj hi
    exact (happ ⟨i, hi⟩ X U Y hx hu hy).1
  · intro i X U hi hx hu
    obtain ⟨Y, hy⟩ := MeasureLimits.read hj hi
    obtain ⟨_, _, hs, hdiff, _⟩ := happ ⟨i, hi⟩ X U Y hx hu hy
    exact ⟨hs, fun r hru hrx => (hun r).mpr ⟨i, Y, hi, hy, hdiff r hru hrx⟩⟩

end IU822Internal.Fair
