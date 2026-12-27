import IU331Copies

/-! §3.3.1. Every factor table is a total internal graph, and the tables
are collected into one graph on the original well-ordered index set.
The color graphs are fixed before the copy or the questions are chosen. -/
open IU16410 IU823FO IU311Internal Classical
noncomputable section
namespace IU331
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : Γ → M.obj} {x y z s t Y f j k e i I p q w n r u v B l mask ar O : M.obj}
set_option maxHeartbeats 5500000
set_option maxRecDepth 8500

def Palette (M : Model.{u}) (mask ar i : M.obj) :=
  if M.mem i mask then Orbits M (read M ar i) else Colors M (read M ar i)
def key (M : Model.{u}) (Y f mask ar i t : M.obj) :=
  let n := read M ar i
  if M.mem i mask then unordered M Y f n (bag M n t) else paint M f n t

theorem vPalette (mask ar : M.obj) (h : V A a) :
    V A (fun x => Palette M mask ar (a x)) := by
  unfold Palette
  apply V.ite
  · exact h.mem (.const _)
  · exact vOrbits ((V.const _).rd h)
  · exact vColors ((V.const _).rd h)
theorem vKey (Y f mask ar : M.obj) (h : V A a) (k : V A b) :
    V A (fun x => key M Y f mask ar (a x) (b x)) := by
  unfold key; dsimp only
  have d := (V.const ar).rd h
  exact V.ite (h.mem (.const _)) (vUnordered Y f d (vBag d k)) (vPaint (.const _) d k)
theorem key_ok (f mask : M.obj) (ht : Tuple M Y (read M ar i) t) :
    M.mem (key M Y f mask ar i t) (Palette M mask ar i) := by
  unfold key Palette; dsimp only
  split
  · exact (orbits _ _).mpr ⟨_,good _ _ _,descent _ ht⟩
  · exact (colors _ _).mpr (good _ _ _)

theorem orbit_match (f : M.obj) (ht : Tuple M Y n t) (_hu : Tuple M Y n u)
    (same : unordered M Y f n (bag M n t) = unordered M Y f n (bag M n u)) :
    ∃ v, Tuple M Y n v ∧ bag M n v = bag M n u ∧ paint M f n t = paint M f n v := by
  have h := own_color f ht
  rw [same] at h
  unfold unordered at h
  rw [mem_cut _ (by repeat' first | with_reducible apply dTuple | with_reducible apply vBag | with_reducible apply vPaint | step311)] at h
  exact h.2

theorem Stable.keys (S : Stable M Y f j I mask ar O) (hi : M.mem i I)
    (ht : Tuple M Y (read M ar i) t) (hu : Tuple M Y (read M ar i) u)
    (wt : Within M j (read M ar i) t) (wu : Within M j (read M ar i) u)
    (same : key M Y f mask ar i t = key M Y f mask ar i u) :
    question M mask ar O i t = question M mask ar O i u := by
  unfold key at same
  dsimp only at same
  by_cases b : M.mem i mask
  · rw [ite_eq_left b,ite_eq_left b] at same
    obtain ⟨v,hv,e,r⟩ := orbit_match _ ht hu same
    have wv : Within M j (read M ar i) v := by unfold Within; rw [e]; exact wu
    rw [S _ hi _ _ ht hv wt wv r]
    unfold question
    rw [ite_eq_left b,ite_eq_left b,e]
  rw [ite_eq_right b,ite_eq_right b] at same
  exact S _ hi _ _ ht hu wt wu same

def factor (M : Model.{u}) (Y f j mask ar O i B : M.obj) :=
  pick M.empty fun z => ∃ t, Tuple M Y (read M ar i) t ∧ Within M j (read M ar i) t ∧
    key M Y f mask ar i t = B ∧ z = question M mask ar O i t

theorem vFactor (Y f j mask ar O : M.obj) (h : V A a) (k : V A b) :
    V A (fun x => factor M Y f j mask ar O (a x) (b x)) := by
  unfold factor; apply V.pick (.const _)
  repeat' first | with_reducible apply dTuple | with_reducible apply dWithin |
    with_reducible apply vKey | with_reducible apply vQuestion | step311

theorem factor_eq (S : Stable M Y f j I mask ar O) (hi : M.mem i I)
    (ht : Tuple M Y (read M ar i) t) (wt : Within M j (read M ar i) t) :
    factor M Y f j mask ar O i (key M Y f mask ar i t) = question M mask ar O i t := by
  unfold factor
  apply pick_spec ⟨t,ht,wt,rfl,rfl⟩
  rintro z ⟨u,hu,wu,e,rfl⟩
  exact S.keys hi hu ht wu wt e

theorem hit_key (C : Covers M Y f j) (hn : M.mem (read M ar i) M.omega)
    (hb : M.mem B (Palette M mask ar i)) :
    ∃ t, Tuple M Y (read M ar i) t ∧ Within M j (read M ar i) t ∧ key M Y f mask ar i t = B := by
  unfold Palette at hb
  unfold key; dsimp only
  by_cases b : M.mem i mask
  · rw [ite_eq_left b] at hb
    obtain ⟨s,hs,w,e⟩ := (C _ hn).2 _ hb
    obtain ⟨t,ht,rfl⟩ := (bags _ _ _).mp hs
    exact ⟨t,ht,w,(ite_eq_left b).trans e⟩
  rw [ite_eq_right b] at hb
  obtain ⟨t,ht,w,e⟩ := (C _ hn).1 _ ((colors _ _).mp hb)
  exact ⟨t,ht,w,(ite_eq_right b).trans e⟩

/-- Literal total functions on all colors or on their permutation orbits.
The last clause states the unordered equation directly on n-element sets. -/
def Answers (M : Model.{u}) (Y f j I mask ar O F : M.obj) :=
  On M I F ∧ ∀ i, M.mem i I →
    let n := read M ar i
    On M (Palette M mask ar i) (read M F i) ∧
    (∀ B, M.mem B (Palette M mask ar i) → M.Ordinal (read M (read M F i) B)) ∧
    (¬ M.mem i mask → ∀ t, Tuple M Y n t → Within M j n t →
      read M (read M O i) t = read M (read M F i) (paint M f n t)) ∧
    (M.mem i mask → ∀ s, M.mem s (Bags M Y n) → M.sub s (bag M (domain M) j) →
      read M (read M O i) s = read M (read M F i) (unordered M Y f n s))

theorem answers (P : Questions M Y I r mask ar O) (C : Covers M Y f j)
    (S : Stable M Y f j I mask ar O) : ∃ F, Answers M Y f j I mask ar O F := by
  obtain ⟨F,g,h⟩ := map_exists I (f:=fun i =>
    tab M (Palette M mask ar i) (factor M Y f j mask ar O i)) (by
      apply vTab
      · exact vPalette _ _ (V.root M)
      exact vFactor _ _ _ _ _ _ (V.root M).up (.last _))
  refine ⟨F,g,fun i hi => ?_⟩
  dsimp only
  rw [h _ hi]
  obtain ⟨a,b⟩ := tab_spec (Palette M mask ar i)
    (vFactor Y f j mask ar O (.const i) (V.root M))
  have d (t) (ht : Tuple M Y (read M ar i) t) (wt : Within M j (read M ar i) t) :=
    (b _ (key_ok f mask ht)).trans (factor_eq S hi ht wt)
  refine ⟨a,?_,?_,?_⟩
  · intro B hb
    have req := P.2.2.2.2 _ hi
    obtain ⟨t,ht,wt,rfl⟩ := hit_key C req.1 hb
    rw [d _ ht wt]
    exact req.2.2 t ht
  · intro no t ht wt
    simpa only [key,question,ite_eq_right no] using (d t ht wt).symm
  intro yes s hs sub
  obtain ⟨t,ht,rfl⟩ := (bags _ _ _).mp hs
  simpa only [key,question,ite_eq_left yes] using (d t ht sub).symm

theorem empty_questions (M : Model.{u}) (Y : M.obj) :
    Questions M Y M.empty (CE321.elemOrder M M.empty) M.empty M.empty M.empty := by
  have h := (family_empty M M.Ordinal).2.1
  exact ⟨ordWell (empty_is_ordinal M),h,h,CE321.emsub _,fun i e => (M.empty_spec i e).elim⟩

/-- Theorem 3.3.1 in an arbitrary model of ZF with internal AD. Both
graphs are fixed on the given HC host. No arity or index is external. -/
theorem printed_3_3_1_AD (M : Model.{u}) (ad : AD M) {Y f j₀ : M.obj}
    (H : Host M Y f) (J₀ : Copy M Y j₀) :
    ∃ R U, Fixed M Y f R U ∧ ∀ j, Copy M Y j → Covers M Y f j ∧
      ∀ I r mask ar O, Questions M Y I r mask ar O →
        ∃ k F, Copy M Y k ∧ Further M j k ∧ Aligned M f k ∧ Covers M Y f k ∧
          Answers M Y f k I mask ar O F := by
  have all (j) (J : Copy M Y j) : Covers M Y f j := by
    obtain ⟨_,K,s,a,_⟩ := common ad H J (empty_questions M Y)
    exact covers K s a
  obtain ⟨R,U,g⟩ := fixed (all _ J₀)
  refine ⟨R,U,g,fun j J => ⟨all _ J,fun I r mask ar O P => ?_⟩⟩
  obtain ⟨k,K,sub,a,b⟩ := common ad H J P
  have C := covers K (j:=k) (fun s hs => ⟨s,hs,rfl⟩) a
  obtain ⟨F,hF⟩ := answers P C b
  exact ⟨k,F,K,sub,a,C,hF⟩
end IU331
