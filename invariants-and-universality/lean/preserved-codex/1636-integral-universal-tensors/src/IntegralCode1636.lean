import IntegralStream1636

/-! Normalize a section using the first matching ordinal in a local
roster. The carrier comprises exactly the normalized labels. -/
noncomputable section
namespace IU.Model1636.Integral
open IU1631 IU1632 IU1645 Cardinal
open scoped Classical
variable {A M : Type} [CompleteBooleanAlgebra A] [AddCommGroup M] {p : A}
    {S : Space A M}

structure Code (S : Space A M) where
  rep : V → M
  total : ∀ x, (⊤ : A) ≤ ⨆ i, S.eq x (rep i)

namespace Code
variable (C : Code S) {x y : M} {a b : Pt A}

def first (x : M) (i : V) := S.eq x (C.rep i) ⊓ (⨆ j : Set.Iio i, S.eq x (C.rep j.val))ᶜ

theorem cover (x : M) : (⊤ : A) ≤ ⨆ i, C.first x i := by
  refine (C.total x).trans (iSup_le fun i => ?_)
  refine wellFounded_lt.induction (C := fun k => S.eq x (C.rep k) ≤ ⨆ i, C.first x i) i ?_
  intro k ih
  let earlier := ⨆ j : Set.Iio k, S.eq x (C.rep j.val)
  have hs : earlier ≤ ⨆ i, C.first x i := iSup_le fun j => ih j.val j.property
  exact (sup_inf_inf_compl (x := S.eq x (C.rep k)) (y := earlier)).ge.trans
    (sup_le (inf_le_right.trans hs) (le_iSup (C.first x) k))

def enc (x : M) : Pt A :=
  let _ : Nonempty V := ⟨zeroColor uncountable_lam.le⟩
  (Index.select (C.first x) (C.cover x)).choose

theorem atEnc (x : M) (i : V) : (C.enc x).piece i ≤ C.first x i := by
  let _ : Nonempty V := ⟨zeroColor uncountable_lam.le⟩
  exact (top_inf_eq _).ge.trans ((Index.select (C.first x) (C.cover x)).choose_spec i)

def dec (a : Pt A) : M := S.mix a C.rep

theorem dec_at (a : Pt A) (i : V) : a.piece i ≤ S.eq (C.dec a) (C.rep i) :=
  S.atMix _ _ _

theorem dec_congr (e : p ≤ a.agree b) : p ≤ S.eq (C.dec a) (C.dec b) :=
  e.trans (iSup_le fun i => S.trans (inf_le_left.trans (C.dec_at a i))
    (S.symm (inf_le_right.trans (C.dec_at b i))))

theorem read (x : M) : p ≤ S.eq (C.dec (C.enc x)) x :=
  le_top.trans ((C.enc x).total.ge.trans (iSup_le fun i =>
    S.trans (C.dec_at _ i) (S.symm ((C.atEnc x i).trans inf_le_left))))

theorem exclude {i j : V} (hij : i < j) (he : p ≤ S.eq x y)
    (hi : p ≤ C.first x i) (hj : p ≤ C.first y j) : p ≤ ⊥ :=
  (le_inf ((S.trans (S.symm he) (hi.trans inf_le_left)).trans
    (le_iSup (fun k : Set.Iio j => S.eq y (C.rep k.val)) ⟨i,hij⟩))
    (hj.trans inf_le_right)).trans_eq inf_compl_eq_bot

theorem exact_code : p ≤ (C.enc x).agree (C.enc y) ↔ p ≤ S.eq x y := by
  refine ⟨fun h => S.trans (S.symm (C.read _)) (S.trans (C.dec_congr h) (C.read _)),fun h => ?_⟩
  refine local_order fun q hq hqp => ?_
  obtain ⟨r,hr,hrq,i,hi⟩ := decideAt (C.enc x) hq
  obtain ⟨t,ht,htr,j,hj⟩ := decideAt (C.enc y) hr
  have he := htr.trans (hrq.trans (hqp.trans h))
  have hx := htr.trans (hi.trans (C.atEnc x i))
  have hy := hj.trans (C.atEnc y j)
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact (ht.not_ge (C.exclude lt he hx hy)).elim
  · exact ⟨t,ht,htr.trans hrq,agreeOf (htr.trans hi) hj⟩
  · exact (ht.not_ge (C.exclude gt (S.symm he) hy hx)).elim

def group : GroupName A lam where
  carrier a := a.agree (C.enc (C.dec a))
  unit := C.enc 0
  inv a := C.enc (- C.dec a)
  mul a b := C.enc (C.dec a + C.dec b)

theorem mem (x : M) : C.group.has p (C.enc x) :=
  C.exact_code.mpr (S.symm (C.read _))

theorem abelian : C.group.abelian ⊤ := by
  refine ⟨⟨?_,C.mem _,fun _ _ _ _ => C.mem _,fun _ _ _ _ _ _ => C.mem _,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro q _ a b ha he
    exact Test.trans (Sec.rev he) (Test.trans ha (C.exact_code.mpr (C.dec_congr he)))
  · intro q _ a b _ he
    exact C.exact_code.mpr (S.neg (C.dec_congr he))
  · intro q _ a b z t _ _ he hf
    exact C.exact_code.mpr (S.add (C.dec_congr he) (C.dec_congr hf))
  · intro q _ a b c _ _ _
    apply C.exact_code.mpr
    refine S.trans (S.add (C.read _) S.refl) (S.symm ?_)
    rw [add_assoc]
    exact S.add S.refl (C.read _)
  · intro q _ a ha
    refine Test.trans (C.exact_code.mpr ?_) (Sec.rev ha)
    simpa only [zero_add] using! S.add (C.read (p := q) 0) (S.refl (x := C.dec a))
  · intro q _ a ha
    refine Test.trans (C.exact_code.mpr ?_) (Sec.rev ha)
    simpa only [add_zero] using! S.add (S.refl (x := C.dec a)) (C.read (p := q) 0)
  · intro q _ a _
    apply C.exact_code.mpr
    simpa only [neg_add_cancel] using! S.add (C.read (p := q) (-C.dec a)) (S.refl (x := C.dec a))
  · intro q _ a b _ _
    exact C.exact_code.mpr (by rw [add_comm];exact S.refl)
end Code
end IU.Model1636.Integral
