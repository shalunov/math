import IU611Schemas

/-! Actual inherited operations and the inner power set. The first
uncountable ordinal is found by minimizing a definable predicate. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α} {p q v w h k s : M.obj}

theorem pairL (hb : Inner M a b) (hc : Inner M a c) : Inner M a (M.pair b c) := by
  apply comprehension (r:=push b (env c)) (F.disj (.eq 0 1) (.eq 0 2))
  · rintro (_|i)
    · exact hb
    exact hc
  · intro x hx
    rcases (z.pair_spec ..).mp hx with rfl|rfl
    · exact hb
    exact hc
  intro x _
  rw [InL,disjH]
  exact z.pair_spec ..

theorem unionL (ha : M.isTrans a) (hb : Inner M a b) : Inner M a (M.sUnion b) := by
  apply comprehension (r:=env b) (F.ex (F.conj (.mem 0 2) (.mem 1 0))) (fun _ => hb)
  · intro x hx
    obtain ⟨y,hy,h⟩ := (z.union_spec ..).mp hx
    exact (hb.down ha hy).down ha h
  intro x _
  rw [InL,exH,z.union_spec]
  apply exists_congr
  intro y
  rw [conjH]
  exact ⟨fun k => ⟨hb.down ha k.1,k⟩,And.right⟩

theorem powerL (ha : M.isTrans a) (hb : Inner M a b) :
    ∃ w, Inner M a w ∧ ∀ x, M.mem x w ↔ Inner M a x ∧ M.sub x b := by
  obtain ⟨w,hw⟩ := separate (M.power b) (P:=Inner M a) (by repeat' levelStep)
  have k (x) : M.mem x w ↔ Inner M a x ∧ M.sub x b := by
    rw [hw,z.power_spec,and_comm]
  refine ⟨w,?_,k⟩
  apply comprehension (r:=env b) (F.sub 0 1) (fun _ => hb) (fun _ h => ((k _).mp h).1)
  intro x hx
  rw [k,and_iff_right hx]
  exact ⟨fun h i _ hi => h i hi,fun h i hi => h i (hx.down ha hi) hi⟩

def Short (M : Sets.{u}) [ZF M] (a x : M.obj) :=
  ∃ f, Inner M a f ∧ M.Map f x M.omega ∧ M.InjOn f x

theorem D.short {a x : α → M.obj} (ha : E.V a) (hx : E.V x) :
    D E (fun i => Short M (a i) (x i)) := by
  unfold Short
  apply D.ex
  apply D.and (D.inner (there ha) here)
  refine ⟨F.injMap 0 1 2,fun i => push i.2 (push (x i.1) (env M.omega)),?_,fun _ => F.injMapH⟩
  rintro (_|_|i)
  · exact here
  · exact there hx
  exact Context.constant _ _

def pickDomain : Formula := F.ex (F.conj (.mem 0 1)
  (.all (.imp (.mem 0 1) (.mem 0 3))))

theorem domainH (ha : M.isTrans a) (ht : Inner M a (M.ordered x y)) (b : M.obj) :
    InL M a pickDomain (push (M.ordered x y) (env b)) ↔ M.mem x b := by
  rw [InL,pickDomain,exH]
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨he,k⟩ := conjH.mp h
    have m : M.mem x u := by
      change M.mem u (M.ordered x y) at he
      rcases (z.pair_spec ..).mp he with rfl|rfl
      · exact single.mpr rfl
      exact (z.pair_spec ..).mpr (.inl rfl)
    exact k x (hu.down ha m) m
  intro hx
  have e : M.mem (M.singleton x) (M.ordered x y) := (z.pair_spec ..).mpr (.inl rfl)
  refine ⟨_,ht.down ha e,conjH.mpr ⟨e,?_⟩⟩
  intro i _ hi
  change M.mem i (M.singleton x) at hi
  change M.mem i b
  rw [single.mp hi]
  exact hx

theorem Short.sub (h : Short M a c) (ha : M.isTrans a) (hb : Inner M a b)
    (sub : M.sub b c) : Short M a b := by
  obtain ⟨f,hf,hm,hinj⟩ := h
  obtain ⟨g,hg,s⟩ := separateL ha hf pickDomain (r:=env b) (fun _ => hb)
  obtain ⟨u,hu,k⟩ := restrictFn (graph hm) sub
  have e : g = u := by
    apply subExt
    · intro t ht
      obtain ⟨ht,h⟩ := (s _).mp ht
      obtain ⟨x,_,rfl⟩ := hm.1 _ ht
      have mx := (domainH ha (hf.down ha ht) b).mp h
      rw [←restricted (graph hm) hu k mx]
      exact hu.2 _ mx
    intro t ht
    have mt := k _ ht
    obtain ⟨x,hx,rfl⟩ := hu.1 _ ht
    exact (s _).mpr ⟨mt,(domainH ha (hf.down ha mt) b).mpr hx⟩
  subst g
  refine ⟨u,hg,⟨hu.1,fun x hx => ⟨?_,hu.2 x hx⟩⟩,?_⟩
  · rw [restricted (graph hm) hu k hx]
    exact (hm.2 _ (sub _ hx)).1
  intro x y hx hy eq
  rw [restricted (graph hm) hu k hx,restricted (graph hm) hu k hy] at eq
  exact hinj _ _ (sub _ hx) (sub _ hy) eq

theorem firstL (ha : M.isTrans a) :
    ∃ i, Inner M a i ∧ ∀ b, M.mem b i ↔ M.Ordinal b ∧ Short M a b := by
  have d : D (Context.base M) (fun i => ¬ Short M a i) := by
    apply D.not; apply D.short;fo
  have bad : ¬ Short M a M.omegaOne := by
    rintro ⟨f,_,k⟩
    exact irreflexive _ ((z.omegaOne_spec _).mpr ⟨omegaOneOrdinal M,f,k⟩)
  obtain ⟨i,hi,ne,mn⟩ := leastOrd d ⟨_,omegaOneOrdinal M,bad⟩
  refine ⟨_,innerOrdinal ha hi,fun b => ⟨fun hb =>
    ⟨memberOrd hi hb,Classical.byContradiction (mn _ hb)⟩,?_⟩⟩
  rintro ⟨hb,k⟩
  rcases ordinalCompare hb hi with rfl|lt|lt
  · exact (ne k).elim
  · exact lt
  exact (ne (k.sub ha (innerOrdinal ha hi) (hb.1 _ lt))).elim

end IU611.L
