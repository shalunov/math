import IU4102EditRow
import IU4102FreeWing
import IU4102FreeCentre
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o N X p u v e k i j l c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁
  h U₀ U D₀ D₂ P Q D A B Z n b d x s t y g M F V₂ V₃ c₂ p₁ p₃ q₃ q₁ z₀ : V}
variable {priv₀ local₀ local₂ : Prop}
variable {r f c T A' B' : V}

theorem restoreWingRow (H : ZF V) (bank : ColumnBank w a I z o e N) (ki : succ k i)
    (rd : RawAddressData w a D) (ra : RawAddressData w a A) (ra' : RawAddressData w a A')
    (old : ∀ m n, (¬ Incident c n ∨ Incident r m) → (LinkBit D i m n ↔ LinkBit A i m n))
    (near : Near w I z o N d A A') :
    ∃ Y, RawAddressData w a Y ∧ OffSplit i D Y ∧ Near w I z o N d D Y ∧
      ∀ m n, (¬ Incident c n ∨ Incident r m) → (LinkBit Y i m n ↔ LinkBit A' i m n) := by
  let keep (m n : V) := ¬ Incident c n ∨ Incident r m
  let mask := alt (.imp (incidentF 4 0) .bot) (incidentF 5 2)
  obtain ⟨Y,ry,off,bits⟩ := editLinks H ki rd
    (fun m n => keep m n ∧ LinkBit A' i m n ∨ ¬ keep m n ∧ LinkBit D i m n)
    (alt (both mask (linkBitF 6 8 2 0)) (both (.imp mask .bot) (linkBitF 7 8 2 0)))
    (push c (push r (push A' (push D fun _ => i))))
    (by intros; simp only [mask,keep,orS,andS,incidentS,sat,Not,linkBitS,push])
    (by
      intro miss m n
      rintro (⟨_,bit⟩|⟨_,bit⟩)
      · exact missingLink ra' miss _ _ bit
      exact missingLink rd miss _ _ bit)
  refine ⟨Y,ry,off,off.preserveNear ki rd ry ?_,?_⟩
  · intro q m n qd pos
    obtain ⟨_,_,mw,nw⟩ := pos.extent bank
    rw [bits _ _ mw nw]
    by_cases free : keep m n
    · simpa only [free,true_and,not_true,false_and,or_false] using
        (old _ _ free).trans (near.keepsLink ra ra' bank ki qd pos)
    simp [free]
  intro m n free
  by_cases ok : m ∈ w ∧ n ∈ w
  · change keep m n at free
    simpa only [free,true_and,not_true,false_and,or_false] using bits m n ok.1 ok.2
  exact iff_of_false (fun h => ok (ry.linkIndices ki h)) (fun h => ok (ra'.linkIndices ki h))

theorem FreeWing.restore (H : ZF V) (bank : ColumnBank w a I z o e N)
    (ki : succ k i) (ij : succ i j)
    (rd : RawAddressData w a D) (ra : RawAddressData w a A) (ra' : RawAddressData w a A')
    (old : FreeWing i j c₃ r f t D A) (near : Near w I z o N d A A') :
    ∃ Y, RawAddressData w a Y ∧ Near w I z o N d D Y ∧ FreeWing i j c₃ r f t Y A' := by
  have ne : i ≠ j := by intro eq; subst i; exact noSelfMem H _ (succMem ij)
  obtain ⟨U,ru,ou,nu,first⟩ := restoreWingRow H bank ki rd ra ra' old.1 near
  obtain ⟨Y,ry,oy,ny,last⟩ := restoreWingRow (c := f) (r := t) H bank ij ru ra ra'
    (fun m n h => (SameSplit.links (ou _ ne.symm) m n).symm.trans (old.2 m n h)) near
  exact ⟨Y,ry,nu.via bank ru ny,fun m n h =>
    (SameSplit.links (oy _ ne) m n).symm.trans (first m n h),last⟩

theorem FreeCentre.restore (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (ki : succ k i)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (rep : Representatives w a L W i p₀ r)
    (rt : RawAddressData w a T) (rb : RawAddressData w a B)
    (old : FreeCentre i c₀ p₀ q₀ T B) (dw : d ∈ w) :
    ∃ h, h ∈ w ∧ ∀ B', RawAddressData w a B' → ClassBits B' i c₀ p₀ →
      Near w I z o N h B B' → ∃ Y, RawAddressData w a Y ∧ Near w I z o N d T Y ∧
        FreeCentre i c₀ p₀ q₀ Y B' := by
  obtain ⟨b,bw,slots⟩ := slotBound H hw num bank dw
  obtain ⟨c,cw,fwd⟩ := forwardBound H hw rep.1.1 bw
  obtain ⟨h,hw',bound⟩ := bank.coordBound H hw num i bw cw
  refine ⟨h,hw',?_⟩
  intro B' rb' classes near
  let keep (m n : V) := Incident c₀ n ∧ ¬ Incident q₀ m
  let mask := both (incidentF 4 0) (.imp (incidentF 5 2) .bot)
  obtain ⟨Y,ry,off,bits⟩ := editLinks H ki rt
    (fun m n => (keep m n ∧ ∃ x, val r m x ∧ LinkBit B' i x n) ∨ ¬ keep m n ∧ LinkBit T i m n)
    (alt (both mask (ex (both (valF 7 3 0) (linkBitF 8 10 0 1))))
      (both (.imp mask .bot) (linkBitF 8 9 2 0)))
    (push c₀ (push q₀ (push r (push B' (push T fun _ => i)))))
    (by intros; simp only [mask,keep,orS,andS,incidentS,sat,Not,linkBitS,valS,exS,push])
    (by
      intro miss m n
      rintro (⟨_,x,_,bit⟩|⟨_,bit⟩)
      · exact missingLink rb' miss _ _ bit
      exact missingLink rt miss _ _ bit)
  have read (m n x : V) (mx : val r m x) (nw : n ∈ w) (free : keep m n) :
      LinkBit Y i m n ↔ LinkBit B' i x n := by
    rw [bits _ _ (typed rep.1.1 mx).1 nw]
    refine ⟨?_,fun bit => .inl ⟨free,x,mx,bit⟩⟩
    rintro (⟨_,y,my,bit⟩|⟨bad,_⟩)
    · exact unique rep.1.1 my mx ▸ bit
    exact (bad free).elim
  refine ⟨Y,ry,off.preserveNear ki rt ry ?_,?_⟩
  · intro q m n qd pos
    obtain ⟨_,ia,mw,nw⟩ := pos.extent bank
    by_cases free : keep m n
    · obtain ⟨x,mx⟩ := total rep.1.1 mw
      obtain ⟨s,spos⟩ := bank.position H hw num ia (typed rep.1.1 mx).2 nw
      obtain ⟨mb,nb⟩ := slots _ _ _ _ qd pos
      have sh := bound _ _ _ (fwd m x mb mx) nb spos
      exact (old x n m (rep.2 _ _ mx) free.1 free.2).symm.trans
        ((near.keepsLink rb rb' bank ki sh spos).trans (read m n x mx nw free).symm)
    rw [bits _ _ mw nw]
    simp [free]
  intro m n u mu inc priv
  obtain ⟨x,ux⟩ := total rep.1.1 (typed mid.classes.labels mu).2
  obtain ⟨s,sn⟩ := id inc
  exact (classes _ _ _ ⟨u,mu,rep.2 _ _ ux⟩ ⟨s,sn,sn⟩).trans
    (read u n x ux (typed mid.common.labels sn).2 ⟨inc,priv⟩).symm

#print axioms restoreWingRow
#print axioms FreeWing.restore
#print axioms FreeCentre.restore
end IU4102.Native
