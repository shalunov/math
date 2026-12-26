import IU11121HullSets
import IU11121Generic

/-! Every consistency witness gives a countable one with the full schema. -/
open IU16410
namespace IU11121.Hull
universe u
variable (M : Sets.{u})

theorem wit1p (op : Request) (p : Formula) (a : E M) (c : Code)
    (h : ∃ z, req M op p (push a.val (run M c)) z) :
    ∃ z : E M, req M op p (push a.val (run M c)) z.val := by
  have eq : run M (.cons (rep M a) c) = push a.val (run M c) := by simp only [run,rep_ok]
  rw [← eq] at h ⊢
  exact wit M op p _ h

theorem wit2p (op : Request) (p : Formula) (a b : E M) (c : Code)
    (h : ∃ z, req M op p (push a.val (push b.val (run M c))) z) :
    ∃ z : E M, req M op p (push a.val (push b.val (run M c))) z.val := by
  have eq : run M (.cons (rep M b) c) = push b.val (run M c) := by simp only [run,rep_ok]
  rw [← eq] at h ⊢
  exact wit1p M op p a _ h

theorem push_eq (s : ℕ → E M) (x : E M) :
    (fun n => (push x s n).val) = push x.val (fun n => (s n).val) := by
  funext n
  cases n <;> rfl

theorem separation (laws : M.ZFC) (p : Formula) (s : ℕ → E M) (a : E M) :
    ∃ b : E M, ∀ x : E M, M.mem x.val b.val ↔ M.mem x.val a.val ∧
      p.holds (small M).mem (push x s) := by
  let c := params M s (width p)
  obtain ⟨z,h⟩ := wit1p M .sep p a c (laws.separation p (run M c) a.val)
  refine ⟨z,fun x => (h x.val).trans (and_congr_right fun _ => ?_)⟩
  have e := holds M p (push x s)
  rw [push_eq] at e
  exact (finite M p _ _ (extend (params_ok M s (width p)) x.val)).trans e.symm

theorem replacement (laws : M.ZFC) (p : Formula) (s : ℕ → E M) (a : E M)
    (h : ∀ x : E M, M.mem x.val a.val → ∃ y : E M,
      p.holds (small M).mem (push y (push x s)) ∧
      ∀ z : E M, p.holds (small M).mem (push z (push x s)) → z = y) :
    ∃ b : E M, ∀ y : E M, M.mem y.val b.val ↔ ∃ x : E M,
      M.mem x.val a.val ∧ p.holds (small M).mem (push y (push x s)) := by
  let c := params M s (width p)
  let P := fun x y => p.holds M.mem (push y (push x (run M c)))
  have eq (x y : E M) : P x.val y.val ↔ p.holds (small M).mem (push y (push x s)) := by
    have e := holds M p (push y (push x s))
    rw [push_eq,push_eq] at e
    exact (finite M p _ _ (extend (extend (params_ok M s (width p)) x.val) y.val)).trans e.symm
  have total (t : M.obj) (ht : M.mem t a.val) : ∃ y, P t y ∧ ∀ z, P t z → z = y := by
    by_contra bad
    obtain ⟨x,hx⟩ := wit1p M .badfun p a c ⟨t,ht,bad⟩
    obtain ⟨y,hy,unique⟩ := h x hx.1
    apply hx.2
    refine ⟨y.val,(eq x y).mpr hy,?_⟩
    intro v hv
    by_contra ne
    obtain ⟨z,hz⟩ := wit2p M .collision p x y c ⟨v,hv,ne⟩
    exact hz.2 (congrArg Subtype.val (unique z ((eq x z).mp hz.1)))
  obtain ⟨z,hz⟩ := wit1p M .repl p a c (laws.replacement p (run M c) a.val total)
  refine ⟨z,fun y => (hz y.val).trans ⟨?_,?_⟩⟩
  · intro w
    obtain ⟨x,hx⟩ := wit2p M .enumerate p a y c w
    exact ⟨x,hx.1,(eq x y).mp hx.2⟩
  · rintro ⟨x,hx,px⟩
    exact ⟨x.val,hx,(eq x y).mpr px⟩

theorem laws (L : M.ZFC) : (small M).ZFC where
  ext a b h := by
    apply Subtype.ext
    apply L.ext
    intro x
    by_contra bad
    obtain ⟨z,hz⟩ := wit3 M .ext a b a ⟨x,bad⟩
    exact hz (h z)
  empty_spec x := L.empty_spec x.val
  pair_spec a b x := (L.pair_spec a.val b.val x.val).trans
    (or_congr ⟨Subtype.ext,congrArg Subtype.val⟩ ⟨Subtype.ext,congrArg Subtype.val⟩)
  union_spec a x := by
    apply (L.union_spec a.val x.val).trans
    constructor
    · exact fun h => wit3 M .member a x x h
    · rintro ⟨b,hb,hx⟩
      exact ⟨b.val,hb,hx⟩
  power_spec a x := (L.power_spec a.val x.val).trans (sub M x a).symm
  infinity := by
    refine ⟨⟨L.infinity.1.1,fun x => L.infinity.1.2 x.val⟩,?_⟩
    intro a h
    apply (sub M _ a).mpr
    apply L.infinity.2
    refine ⟨h.1,?_⟩
    intro x hx
    by_contra bad
    obtain ⟨z,hz⟩ := wit3 M .induction a a a ⟨x,hx,bad⟩
    exact hz.2 (h.2 z hz.1)
  foundation a ne := by
    obtain ⟨z,hz⟩ := wit3 M .foundation a a a (L.foundation _ (fun he => ne (Subtype.ext he)))
    exact ⟨z,hz.1,fun x => hz.2 x.val⟩
  separation := separation M L
  replacement := replacement M L
  application f x y h u := by
    apply Subtype.ext
    apply L.application f.val x.val y.val h
    intro t ht
    by_contra bad
    obtain ⟨z,hz⟩ := wit3 M .application f x y ⟨t,ht,bad⟩
    exact hz.2 (congrArg Subtype.val (u z hz.1))
  choice a := by
    obtain ⟨z,hz⟩ := wit3 M .ordinal a a a (L.choice _)
    exact ⟨z,(ord M z).mpr hz.1,(equinum M a z).mpr hz.2⟩
  omegaOne_spec := next M _ _ L.omegaOne_spec
  omegaTwo_spec := next M _ _ L.omegaTwo_spec
  K_spec := high M L

theorem countable_model (h : ConZFC) : ∃ A : ZFCModel.{0}, Countable A.obj := by
  obtain ⟨A⟩ := h
  exact ⟨⟨small A.toSets,laws A.toSets A.laws⟩,
    Set.countable_range (fun c => run A.toSets c 0)⟩

theorem countable_ground (h : ConZFC) :
    ∃ A : ZFCModel.{0}, Countable A.obj ∧
      ∀ (k j x b ν p : A.obj), FairProduct A.toSets k j x b ν →
        Positive A.toSets b ν p →
        ∃ G, GroundFilter A.toSets b ν G ∧ p ∈ G := by
  obtain ⟨A,hA⟩ := countable_model h
  exact ⟨A,hA,fun _ _ _ _ _ _ fair => generic_below A.laws fair.2.2.2.1⟩

#print axioms countable_model
#print axioms countable_ground
end IU11121.Hull
