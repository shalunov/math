import SINRadius16410
import CardinalPreservation16410

/-! Genuine positive and cofinally large denominators for the dyadic
chain calculation, on the original model's internal omega.
All exponent steps are a coded finite cardinal multiplication by two. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

def TimesTwo (M : ZFCModel.{0}) (two a b : M.obj) : Prop :=
  ∃ P, M.Product two a P ∧ M.Equinum P b

theorem dTimesTwo (M : ZFCModel.{0}) (two a b : Nat) :
    M.D (fun s => TimesTwo M (s two) (s a) (s b)) := by
  have prod (x y z : Nat) : M.D (fun s => M.Product (s x) (s y) (s z)) := by
    unfold Sets.Product
    sets16410
  unfold TimesTwo
  apply D.some
  exact (prod (two+1) (a+1) 0).both (D.equi M 0 (b+1))

private theorem nat_le_to_sub {a b : M.obj} (ha : M.mem a M.omega) (hb : M.mem b M.omega)
    (j : M.AtMost a b) : M.sub a b := by
  rcases M.omega_ord.2.2 _ _ ha hb with e|h|h
  · rintro x hx
    exact e ▸ hx
  · exact M.omega_ord.2.1 _ hb _ h
  · exact (smaller (M.finite_card ha) h j).elim

private theorem succ_mono {a b : M.obj} (ha : M.mem a M.omega) (hb : M.mem b M.omega)
    (h : M.AtMost a b) : M.AtMost (M.succ a) (M.succ b) := by
  rcases M.omega_ord.2.2 _ _ ha hb with e|less|more
  · rw [e]
    exact M.refl_bound _
  · apply sub_bound
    intro z hz
    apply (M.mem_succ _ _).mpr
    exact .inl (((M.mem_succ _ _).mp hz).elim (M.omega_ord.2.1 _ hb _ less _)
      (fun q => q.symm ▸ less))
  · exact (smaller (M.finite_card ha) more h).elim

private theorem zero_mem_pos {a : M.obj} (ha : M.mem a M.omega) (nea : a ≠ M.empty) :
    M.mem M.empty a := by
  rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 ha with e|h|h
  · exact (nea e.symm).elim
  · exact h
  · exact (M.laws.empty_spec _ h).elim

private theorem double_step {a b : M.obj} (ha : M.mem a M.omega) (nea : a ≠ M.empty)
    (h : TimesTwo M M.two a b) : M.AtMost (M.succ a) b := by
  obtain ⟨P,hP,e⟩ := h
  have zeroTwo : M.mem M.empty M.two := (M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl)))
  have oneTwo : M.mem M.one M.two := (M.mem_succ _ _).mpr (.inr rfl)
  have diff01 : M.empty ≠ M.one := (M.succ_ne M.empty).symm
  obtain ⟨r,hr⟩ := M.relate (M.succ a) P (push a (push M.empty (M.env M.one)))
    (fun s => (M.mem (s 0) (s 2) ∧ s 1 = M.ordered (s 3) (s 0)) ∨
      (s 0 = s 2 ∧ s 1 = M.ordered (s 4) (s 3))) (by sets16410)
  change M.Rel (M.succ a) P r (fun x y =>
    (M.mem x a ∧ y = M.ordered M.empty x) ∨ (x = a ∧ y = M.ordered M.one M.empty)) at hr
  have inj : M.AtMost (M.succ a) P := by
    apply disjoint_codes hr
    · intro x hx
      rcases (M.mem_succ _ _).mp hx with hx|rfl
      · exact ⟨_,(hP _).mpr ⟨M.empty,x,zeroTwo,hx,rfl⟩,.inl ⟨hx,rfl⟩⟩
      · exact ⟨_,(hP _).mpr ⟨M.one,M.empty,oneTwo,zero_mem_pos ha nea,rfl⟩,.inr ⟨rfl,rfl⟩⟩
    · intro x y z _ _ _ p q
      rcases p with ⟨_,px⟩|⟨ex,px⟩ <;> rcases q with ⟨_,py⟩|⟨ey,py⟩
      · exact (ordered_inj (px.symm.trans py)).2
      · exact (diff01 (ordered_inj (px.symm.trans py)).1).elim
      · exact (diff01 (ordered_inj (py.symm.trans px)).1).elim
      · exact ex.trans ey.symm
  exact ZFCModel.trans inj (small_of_equinum e)

/-- Single coded graph of all $2^n$ in the model, including nonstandard
indices. The literals are the actual finite-cardinal doubles. -/
structure DyadicDenominators (M : ZFCModel.{0}) (f : M.obj) : Prop where
  map : M.Map f M.omega M.omega
  first : M.app f M.empty = M.one
  next : ∀ n, M.mem n M.omega → TimesTwo M M.two (M.app f n) (M.app f (M.succ n))
  lower : ∀ n, M.mem n M.omega → M.mem n (M.app f n)

theorem dyadic_denominators : ∃ f, DyadicDenominators M f := by
  have zero := M.laws.infinity.1.1
  have succ := M.laws.infinity.1.2
  have oneNat : M.mem M.one M.omega := succ _ zero
  have twoNat : M.mem M.two M.omega := succ _ oneNat
  obtain ⟨r,hr⟩ := M.relate M.omega M.omega (M.env M.two)
    (fun s => TimesTwo M (s 2) (s 0) (s 1)) (dTimesTwo M 5 0 1)
  obtain ⟨d,dm,dread⟩ := select hr (fun a ha => by
    obtain ⟨P,hP⟩ := M.cartesian M.two a
    obtain ⟨b,hb,e⟩ := finite_radius_product twoNat ha hP
    exact ⟨b,hb,P,hP,e⟩)
  obtain ⟨f,fm,fr⟩ := M.iterate dm oneNat
  have first : M.app f M.empty = M.one := map_at fm fr.1
  have next (n) (hn : M.mem n M.omega) : TimesTwo M M.two (M.app f n) (M.app f (M.succ n)) := by
    exact (M.run_eval dm fm fr n hn).symm ▸ dread _ (fm.2 _ hn).1
  have low : ∀ n, M.mem n M.omega → M.mem n (M.app f n) := by
    have all : ∀ n, M.mem n M.omega → ∀ d, M.atPair f n d → M.mem n d := by
      refine M.induct (M.env f) (fun s => ∀ d, M.atPair (s 1) (s 0) d → M.mem (s 0) d)
        (by sets16410) ?_ ?_
      · intro d hd
        have eq : d = M.one := (map_at fm hd).symm.trans first
        exact eq.symm ▸ (M.mem_succ _ _).mpr (.inr rfl)
      · intro n hn ih b hb
        change M.atPair f (M.succ n) b at hb
        change M.mem (M.succ n) b
        have old : M.mem n (M.app f n) := ih _ (fm.2 _ hn).2
        have dne : M.app f n ≠ M.empty := nonempty_set old
        have bigger := double_step (fm.2 _ hn).1 dne (next n hn)
        have natNew := (fm.2 _ (succ _ hn)).1
        have natOld := (fm.2 _ hn).1
        have below : M.sub (M.succ (M.app f n)) (M.app f (M.succ n)) :=
          nat_le_to_sub (succ _ natOld) natNew bigger
        have proper : M.mem (M.succ n) (M.succ (M.app f n)) := by
          have natSn := succ _ hn
          rcases M.omega_ord.2.2 _ _ natSn natOld with e|h|h
          · exact (M.mem_succ _ _).mpr (.inr e)
          · exact (M.mem_succ _ _).mpr (.inl h)
          · rcases (M.mem_succ _ _).mp h with h|e
            · exact (not_self M _ (M.omega_ord.2.1 _ natOld _ old _ h)).elim
            · exact (not_self M _ (e ▸ old)).elim
        exact (map_at fm hb) ▸ below _ proper
    exact fun n hn => all n hn _ (fm.2 n hn).2
  exact ⟨f,fm,first,next,low⟩

theorem dyadic_positive {f : M.obj} (D : DyadicDenominators M f) {n : M.obj}
    (hn : M.mem n M.omega) : M.app f n ≠ M.empty := nonempty_set (D.lower n hn)

theorem dyadic_strict_growth {f : M.obj} (D : DyadicDenominators M f) {n : M.obj}
    (hn : M.mem n M.omega) : M.mem (M.app f n) (M.app f (M.succ n)) := by
  have h := (D.map.2 _ hn).1
  exact nat_le_to_sub (M.laws.infinity.1.2 _ h)
    (D.map.2 _ (M.laws.infinity.1.2 _ hn)).1 (double_step h (dyadic_positive D hn) (D.next n hn))
    _ ((M.mem_succ _ _).mpr (.inr rfl))

end IU16410.SINMetric

#print axioms IU16410.SINMetric.dTimesTwo
#print axioms IU16410.SINMetric.dyadic_denominators
#print axioms IU16410.SINMetric.dyadic_positive
#print axioms IU16410.SINMetric.dyadic_strict_growth
