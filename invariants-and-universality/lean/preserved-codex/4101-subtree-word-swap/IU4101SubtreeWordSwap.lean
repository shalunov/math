import IU4101PhysicalChildFiber

open IU16410 IU823FO IU4101ADRecoding IU4101RawPayload IU4101FrozenAncestors
open IU4101PhysicalChildFiber IU4101ChartLift IU4101PhysicalTopology IU4102.Native Classical
noncomputable section
namespace IU4101SubtreeWordSwap
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 85000000
set_option maxRecDepth 18000

def initial (p : M.obj) (n : N M) :=
  graphSet n.v (read M p)

theorem initial_code {p : Γ → M.obj} {n : Γ → N M} (dp : V A p) (dn : Num A n) :
    V A (fun x => initial (p x) (n x)) :=
  graphSet_code dn.v (dp.up.rd (V.last A))

theorem initial_read {p : M.obj} {n d : N M} (g : IU4103.maps p d.v M.omega) (nd : n ≤ d) :
    IU4103.maps (initial p n) n.v M.omega ∧
    ∀ i : N M, i < n → read M (initial p n) i.v = read M p i.v := by
  obtain ⟨g',ev⟩ := built_graph n.v (P:=IU4102.el M.omega)
    ((V.const p).rd (V.root M)) (fun i hi => by
      let j : N M := ⟨i,IU311Internal.bounded_nat n i hi⟩
      have jd : j < d := tll hi nd
      exact (IU4103.typed g (legal_read_old g jd)).2)
  exact ⟨g',fun i hi => read_old g' ((ev i.v _).mpr ⟨hi,rfl⟩)⟩

theorem initial_past {p : M.obj} {n d : N M} (g : IU4103.maps p d.v M.omega) (nd : n ≤ d) :
    IU4103.past p n.v (initial p n) := by
  let f (i : M.obj) := read M p i
  have total : ∀ i, M.mem i n.v → M.mem (f i) M.omega := by
    intro i hi
    let j : N M := ⟨i,IU311Internal.bounded_nat n i hi⟩
    exact (IU4103.typed g (legal_read_old g (tll (show j < n from hi) nd))).2
  obtain ⟨gg,ev⟩ := built_graph n.v (P:=IU4102.el M.omega) ((V.const p).rd (V.root M)) total
  intro t
  constructor
  · intro ht
    obtain ⟨i,y,hi,_,tp⟩ := gg.1 _ ht
    have eq := (pair_iff _ _ _).mp tp
    have ee := (ev i y).mp ((val_iff _ _ _).mpr (by
      change M.mem (M.ordered i y) (initial p n)
      change M.mem t (initial p n) at ht
      rwa [eq] at ht))
    let k : N M := ⟨i,IU311Internal.bounded_nat n i hi⟩
    refine ⟨?_, i,hi,y,tp⟩
    rw [eq,ee.2]
    exact (val_iff _ _ _).mp (legal_read_old g (tll (show k < n from hi) nd))
  · rintro ⟨tp,i,hi,y,gr⟩
    have eq := (pair_iff _ _ _).mp gr
    let k : N M := ⟨i,IU311Internal.bounded_nat n i hi⟩
    have v : IU4102.val p i y := (val_iff _ _ _).mpr (by
      change M.mem (M.ordered i y) p
      change M.mem t p at tp
      rwa [eq] at tp)
    rw [eq]
    exact (val_iff _ _ _).mp ((ev i y).mpr ⟨hi,(read_old g v).symm⟩)

def flipDigit (x y k : N M) := if k = x then y else if k = y then x else k

theorem flip_code {x y k : Γ → N M} (dx : Num A x) (dy : Num A y) (dk : Num A k) :
    Num A (fun t => flipDigit (x t) (y t) (k t)) :=
  Num.cond (dk.eq dx) dy (Num.cond (dk.eq dy) dx dk)

theorem flip_flip (x y k : N M) : flipDigit x y (flipDigit x y k) = k := by
  by_cases h : x = y
  · subst y
    by_cases e : k = x <;> simp [flipDigit,e]
  · by_cases e : k = x
    · subst k
      simp [flipDigit,Ne.symm h]
    · by_cases h' : k = y
      · subst k
        simp [flipDigit,Ne.symm h]
      · simp [flipDigit,e,h']

def transformed (parent p : M.obj) (n x y : N M) (i : M.obj) :=
  if i = n.v ∧ initial p n = parent then (flipDigit x y (asN M (read M p i))).v
  else read M p i

theorem transformed_code {parent p i : Γ → M.obj} {n x y : Γ → N M}
    (dP : V A parent) (dp : V A p) (di : V A i)
    (dn : Num A n) (dx : Num A x) (dy : Num A y) :
    V A (fun t => transformed (parent t) (p t) (n t) (x t) (y t) (i t)) :=
  V.ite ((di.eq dn.v).and ((initial_code dp dn).eq dP))
    (flip_code dx dy (Num.norm (dp.rd di))).v (dp.rd di)

def swapWord (parent p : M.obj) (n x y d : N M) :=
  graphSet d.v (transformed parent p n x y)

theorem swap_word_code {parent p : Γ → M.obj} {n x y d : Γ → N M}
    (dP : V A parent) (dp : V A p) (dn : Num A n) (dx : Num A x) (dy : Num A y) (dd : Num A d) :
    V A (fun t => swapWord (parent t) (p t) (n t) (x t) (y t) (d t)) :=
  graphSet_code dd.v (transformed_code dP.up dp.up (V.last A) dn.up dx.up dy.up)

theorem swap_word_read {p : M.obj} {d : N M} (g : IU4103.maps p d.v M.omega)
    (parent : M.obj) (n x y : N M) :
    IU4103.maps (swapWord parent p n x y d) d.v M.omega ∧
    ∀ i : N M, i < d → read M (swapWord parent p n x y d) i.v = transformed parent p n x y i.v := by
  obtain ⟨gg,ev⟩ := built_graph d.v (P:=IU4102.el M.omega)
    (transformed_code (V.const parent) (V.const p) (V.root M) (Num.const n) (Num.const x) (Num.const y))
    (fun i hi => by
      unfold transformed
      split
      · exact (flipDigit x y (asN M (read M p i))).ok
      · exact (IU4103.typed g (legal_read_old g hi)).2)
  exact ⟨gg,fun i hi => read_old gg ((ev i.v _).mpr ⟨hi,rfl⟩)⟩

theorem no_change_before {p : M.obj} {d : N M} (g : IU4103.maps p d.v M.omega)
    (parent : M.obj) (n x y : N M) {i : N M} (id' : i < d) (ne : i ≠ n) :
    read M (swapWord parent p n x y d) i.v = read M p i.v := by
  rw [(swap_word_read g parent n x y).2 i id',transformed,ite_eq_right]
  exact fun q => ne (N.ext q.1)

theorem branch_test_stable (H : IU4102.ZF M.obj) {p : M.obj} {d : N M} (g : IU4103.maps p d.v M.omega)
    (parent : M.obj) {n : N M} (nd : n ≤ d) (x y : N M) :
    initial (swapWord parent p n x y d) n = initial p n := by
  obtain ⟨h,_⟩ := swap_word_read g parent n x y
  obtain ⟨f,rf⟩ := initial_read g nd
  obtain ⟨e,re⟩ := initial_read h nd
  apply IU4101TargetRows.old_graph_eq_read H e f
  intro i hi
  let k : N M := ⟨i,IU311Internal.bounded_nat n i hi⟩
  have l : k < n := hi
  exact (re k l).trans ((no_change_before g parent n x y (tll l nd) (ne_of_lt l)).trans (rf k l).symm)

theorem swap_involution (H : IU4102.ZF M.obj) {p : M.obj} {d : N M} (g : IU4103.maps p d.v M.omega)
    (parent : M.obj) (n x y : N M) :
    swapWord parent (swapWord parent p n x y d) n x y d = p := by
  let q := swapWord parent p n x y d
  let t := swapWord parent q n x y d
  have h := (swap_word_read g parent n x y).1
  have ht := (swap_word_read h parent n x y).1
  apply IU4101TargetRows.old_graph_eq_read H ht g
  intro j hj
  let k : N M := ⟨j,IU311Internal.bounded_nat d j hj⟩
  change read M t k.v = read M p k.v
  by_cases e : k = n
  · have nd : n < d := e ▸ (show k < d from hj)
    rw [e]
    change read M (swapWord parent q n x y d) n.v = read M p n.v
    have stable := branch_test_stable H g parent (le_of_lt nd) x y
    rw [(swap_word_read h parent n x y).2 n nd,transformed,stable]
    by_cases same : initial p n = parent
    · rw [ite_eq_left ⟨rfl,same⟩,(swap_word_read g parent n x y).2 n nd,transformed,ite_eq_left ⟨rfl,same⟩,asN_v,flip_flip]
      let kk : N M := ⟨read M p n.v,(IU4103.typed g (legal_read_old g nd)).2⟩
      exact congrArg N.v (asN_v kk)
    · rw [ite_eq_right (fun h => same h.2),(swap_word_read g parent n x y).2 n nd,
        transformed,ite_eq_right (fun h => same h.2)]
  · exact (no_change_before h parent n x y hj e).trans (no_change_before g parent n x y hj e)


theorem nested_initial (H : IU4102.ZF M.obj) {p : M.obj} {d m n : N M}
    (g : IU4103.maps p d.v M.omega) (md : m ≤ d) (nm : n ≤ m) :
    initial (initial p m) n = initial p n := by
  obtain ⟨gm,rm⟩ := initial_read g md
  obtain ⟨a,ra⟩ := initial_read gm nm
  obtain ⟨b,rb⟩ := initial_read g (ll nm md)
  apply IU4101TargetRows.old_graph_eq_read H a b
  intro i hi
  let j : N M := ⟨i,IU311Internal.bounded_nat n i hi⟩
  exact (ra j hi).trans ((rm j (tll hi nm)).trans (rb j hi).symm)

theorem swap_initial (H : IU4102.ZF M.obj) {p : M.obj} {d m : N M}
    (g : IU4103.maps p d.v M.omega) (md : m ≤ d) (parent : M.obj) (n x y : N M) :
    initial (swapWord parent p n x y d) m = swapWord parent (initial p m) n x y m := by
  obtain ⟨p₁,rp₁⟩ := swap_word_read g parent n x y
  obtain ⟨p₂,rp₂⟩ := initial_read g md
  obtain ⟨s,rs⟩ := initial_read p₁ md
  obtain ⟨t,rt⟩ := swap_word_read p₂ parent n x y
  apply IU4101TargetRows.old_graph_eq_read H s t
  intro i hi
  let j : N M := ⟨i,IU311Internal.bounded_nat m i hi⟩
  have jm : j < m := hi
  have jd : j < d := tll jm md
  refine (rs j jm).trans ((rp₁ j jd).trans ?_)
  rw [rt j jm,transformed,transformed,rp₂ j jm]
  by_cases h : j.v = n.v
  · have e : j = n := N.ext h
    have nm : n < m := e ▸ jm
    rw [nested_initial H g md (le_of_lt nm)]
  · simp [h]

/-- A genuine simultaneous swap of two successor cones at the same
parent commutes with every original finite restriction of the
address word, including all depths earlier than the split. -/
theorem swaps_preserve_prefix (H : IU4102.ZF M.obj) {p q : M.obj} {d m : N M}
    (g : IU4103.maps p d.v M.omega) (md : m ≤ d) (parent : M.obj) (n x y : N M)
    (pq : IU4103.past p m.v q) :
    IU4103.past (swapWord parent p n x y d) m.v (swapWord parent q n x y m) := by
  have e := IU4103.pastUnique H (initial_past g md) pq
  rw [←e,←swap_initial H g md]
  exact initial_past (swap_word_read g parent n x y).1 md

end IU4101SubtreeWordSwap
