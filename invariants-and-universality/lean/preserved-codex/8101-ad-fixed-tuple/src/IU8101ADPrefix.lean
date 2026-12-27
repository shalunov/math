import IU8101ADArray

/-! Internal finite prefixes and an initial array retaining any specified
representative of the head. No goodness or continuation tests enter here. -/
open IU16410 IU823FO Classical
open IU641.FO (pick_set)
noncomputable section
namespace IU8101.FO
universe u
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

def initial (M : Model.{u}) (n : M.obj) :=
  pick M.empty (fun I => ∀ i, M.mem i I ↔ M.mem i M.omega ∧ M.mem i n)

theorem mem_prefix (M : Model.{u}) (n i : M.obj) :
    M.mem i (initial M n) ↔ M.mem i M.omega ∧ M.mem i n :=
  pick_set M (sep M.omega ((V.root M).mem (V.const n))) i

theorem prefixV {n : Γ → M.obj} (hn : V A n) :
    V A (fun a => initial M (n a)) := by
  unfold initial
  apply V.pick (V.const _)
  fo

theorem lt_prefix (n i : N M) : M.mem i.v (initial M n.v) ↔ i < n := by
  rw [mem_prefix,and_iff_right i.ok]
  rfl

theorem prefix_sub (n : N M) : M.sub (initial M n.v) M.omega :=
  fun _ hi => ((mem_prefix _ _ _).mp hi).1

theorem prefix_mono {n m : N M} (h : n ≤ m) : M.sub (initial M n.v) (initial M m.v) := by
  intro i hi
  let j : N M := ⟨i,prefix_sub n i hi⟩
  exact (lt_prefix m j).mpr (tll ((lt_prefix n j).mp hi) h)

def rest (M : Model.{u}) (I s : M.obj) := tab M I (read M s)

theorem rest_spec (M : Model.{u}) (I s : M.obj) :
    On M I (rest M I s) ∧ ∀ i, M.mem i I → read M (rest M I s) i = read M s i :=
  tab_spec I ((V.const s).rd (V.root M))

theorem restV {I s : Γ → M.obj} (hI : V A I) (hs : V A s) :
    V A (fun a => rest M (I a) (s a)) := by
  unfold rest tab
  apply V.pick (V.const _)
  fo

theorem rest_rest {I J : M.obj} (a : M.sub I J) (s : M.obj) :
    rest M I (rest M J s) = rest M I s := by
  apply On.ext (rest_spec _ _ _).1 (rest_spec _ _ _).1
  intro i hi
  rw [(rest_spec _ _ _).2 i hi,(rest_spec _ _ _).2 i (a _ hi),(rest_spec _ _ _).2 i hi]

theorem rest_mem {X I J s : M.obj} (a : M.sub I J) (h : M.mem s (Part M X J)) :
    M.mem (rest M I s) (Part M X I) := by
  refine (mem_part _ _ _ _).mpr ⟨(rest_spec _ _ _).1,fun i hi => ?_⟩
  rw [(rest_spec _ _ _).2 i hi]
  exact ((mem_part _ _ _ _).mp h).2 i (a i hi)

theorem rest_Q {X E I J t : M.obj} (a : M.sub I J) (h : M.mem t (Q M X E J)) :
    M.mem (rest M I t) (Q M X E I) := by
  refine (mem_Q _ _ _ _ _).mpr ⟨(rest_spec _ _ _).1,fun i hi => ?_⟩
  rw [(rest_spec _ _ _).2 i hi]
  exact ((mem_Q _ _ _ _ _).mp h).2 i (a i hi)

theorem q_rest {I J : M.obj} (a : M.sub I J) (X E s : M.obj) :
    q M X E I (rest M I s) = rest M I (q M X E J s) := by
  apply On.ext (q_spec _ _ _ _ _).1 (rest_spec _ _ _).1
  intro i hi
  rw [(q_spec _ _ _ _ _).2 i hi,(rest_spec _ _ _).2 i hi,(rest_spec _ _ _).2 i hi,
    (q_spec _ _ _ _ _).2 i (a _ hi)]

/-- Replace precisely I in the initial array by the prescribed values. -/
def patch (M : Model.{u}) (I x r : M.obj) :=
  tab M M.omega fun i => if M.mem i I then read M r i else read M x i

theorem patch_spec (M : Model.{u}) (I x r : M.obj) :
    On M M.omega (patch M I x r) ∧ ∀ i, M.mem i M.omega →
      read M (patch M I x r) i = if M.mem i I then read M r i else read M x i :=
  tab_spec M.omega (V.ite ((V.root M).mem (V.const I))
    ((V.const r).rd (V.root M)) ((V.const x).rd (V.root M)))

theorem patch_fixed {X E I x r t : M.obj} (a : M.sub I M.omega)
    (hx : M.mem x (Part M X M.omega)) (ex : q M X E M.omega x = t)
    (hr : M.mem r (Part M X I)) (er : q M X E I r = rest M I t) :
    M.mem (patch M I x r) (Part M X M.omega) ∧
      q M X E M.omega (patch M I x r) = t ∧ rest M I (patch M I x r) = r := by
  have k := patch_spec M I x r
  refine ⟨(mem_part _ _ _ _).mpr ⟨k.1,fun i hi => ?_⟩,?_,?_⟩
  · rw [k.2 i hi]
    by_cases b : M.mem i I
    · rw [ite_eq_left b]
      exact ((mem_part _ _ _ _).mp hr).2 i b
    · rw [ite_eq_right b]
      exact ((mem_part _ _ _ _).mp hx).2 i hi
  · have onT : On M M.omega t := ex ▸ (q_spec M X E M.omega x).1
    apply On.ext (q_spec _ _ _ _ _).1 onT
    intro i hi
    rw [(q_spec _ _ _ _ _).2 i hi,k.2 i hi]
    by_cases b : M.mem i I
    · rw [ite_eq_left b,← (q_spec _ _ _ _ _).2 i b,er,(rest_spec _ _ _).2 i b]
    · rw [ite_eq_right b,← (q_spec _ _ _ _ _).2 i hi,ex]
  · apply On.ext (rest_spec _ _ _).1 ((mem_part _ _ _ _).mp hr).1
    intro i hi
    rw [(rest_spec _ _ _).2 i hi,k.2 i (a i hi),ite_eq_left hi]

/-- The single array works at every internal length, including nonstandard
lengths. The witness P is the internal graph of its entire prefix sequence.
A specified representative of any head can replace exactly that head. -/
theorem fixed_tuple_array {X E Dm C : M.obj} (ad : AD M) (e : Family M X E)
    (d : Presented M X Dm C) (t : M.obj) (ht : M.mem t (Q M X E M.omega)) :
    ∃ x P, M.mem x (Part M X M.omega) ∧ q M X E M.omega x = t ∧ On M M.omega P ∧
      ∀ n : N M, read M P n.v = rest M (initial M n.v) x ∧
        M.mem (read M P n.v) (Part M X (initial M n.v)) ∧
        q M X E (initial M n.v) (read M P n.v) = rest M (initial M n.v) t ∧
        (∀ m : N M, n ≤ m → rest M (initial M n.v) (read M P m.v) = read M P n.v) ∧
        ∀ r, M.mem r (Part M X (initial M n.v)) →
          q M X E (initial M n.v) r = rest M (initial M n.v) t →
          M.mem (patch M (initial M n.v) x r) (Part M X M.omega) ∧
          q M X E M.omega (patch M (initial M n.v) x r) = t ∧
          rest M (initial M n.v) (patch M (initial M n.v) x r) = r := by
  obtain ⟨x,hx,ex⟩ := q_onto ad e d (fun _ h => h) t ht
  have k := tab_spec M.omega (restV (prefixV (V.root M)) (V.const x))
  refine ⟨x,_,hx,ex,k.1,fun n => ⟨k.2 _ n.ok,?_,?_,?_,?_⟩⟩
  · rw [k.2 _ n.ok]
    exact rest_mem (prefix_sub n) hx
  · rw [k.2 _ n.ok,q_rest (prefix_sub n),ex]
  · intro m h
    rw [k.2 _ m.ok,k.2 _ n.ok,rest_rest (prefix_mono h)]
  · exact fun _ hr er => patch_fixed (prefix_sub n) hx ex hr er

end IU8101.FO
