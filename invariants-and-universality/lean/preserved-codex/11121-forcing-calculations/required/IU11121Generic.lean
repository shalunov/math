import IU11121Rows
import Mathlib.SetTheory.Cardinal.Regular

/-! The ground-model random preorder and its external generic filter.
The construction uses external countability only for listing dense sets.
It does not assert a truth lemma for the resulting quotient of names. -/
namespace IU11121
open IU16410
universe u
variable {M : Sets.{u}} {x b ν p q r k j : M.obj}

theorem stronger_self (laws : M.ZFC) (pr : Probability M x b ν) (a : M.obj) :
    Stronger M ν a a :=
  ⟨M.empty,fun t => ⟨fun h => (laws.empty_spec t h).elim,
    fun h => (h.2 h.1).elim⟩,pr.2.2.2.1⟩

theorem stronger_trans (laws : M.ZFC) (pr : Probability M x b ν)
    (hp : M.mem p b) (hq : M.mem q b) (hr : M.mem r b)
    (pq : Stronger M ν p q) (qr : Stronger M ν q r) : Stronger M ν p r := by
  obtain ⟨s,ds,zs⟩ := pq
  obtain ⟨t,dt,zt⟩ := qr
  obtain ⟨a,da⟩ := difference laws p r
  have diff := pr.1.2.2.1
  refine ⟨a,da,?_⟩
  apply split_null laws pr (diff p r a hp hr da) (diff p q s hp hq ds) zs
  intro u mu du
  apply split_null laws pr mu (diff q r t hq hr dt) zt
  intro v _ dv
  have emp : v = M.empty := by
    apply laws.ext
    intro z
    refine ⟨?_,fun h => (laws.empty_spec z h).elim⟩
    intro h
    have vv := (dv z).mp h
    have uu := (du z).mp vv.1
    have aa := (da z).mp uu.1
    exact (uu.2 ((ds z).mpr ⟨aa.1,fun hq' => vv.2 ((dt z).mpr ⟨hq',aa.2⟩)⟩)).elim
  exact emp.symm ▸ pr.2.2.2.1

def GroundFilter (A : Sets.{u}) (events law : A.obj) (G : Set A.obj) : Prop :=
  G.Nonempty ∧ (∀ p ∈ G, Positive A events law p) ∧
  (∀ p ∈ G, ∀ q, Positive A events law q → Stronger A law p q → q ∈ G) ∧
  (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, Stronger A law r p ∧ Stronger A law r q) ∧
  ∀ D, Dense A events law D → ∃ p ∈ G, A.mem p D

theorem generic_below [Countable M.obj] (laws : M.ZFC) (pr : Probability M x b ν)
    (start : Positive M b ν p) : ∃ G, GroundFilter M b ν G ∧ p ∈ G := by
  classical
  have : Nonempty M.obj := ⟨p⟩
  obtain ⟨D,surj⟩ := exists_surjective_nat M.obj
  let P := {a // Positive M b ν a}
  let R (u v : P) := Stronger M ν u.val v.val
  have refl (u : P) : R u u := stronger_self laws pr u.val
  have trans (u v w : P) : R u v → R v w → R u w :=
    stronger_trans laws pr u.property.1 v.property.1 w.property.1
  have step (n : ℕ) (u : P) : ∃ v : P, R v u ∧ (Dense M b ν (D n) → M.mem v.val (D n)) := by
    by_cases h : Dense M b ν (D n)
    · obtain ⟨v,hv,le⟩ := h.2 u.val u.property
      exact ⟨⟨v,h.1 v hv⟩,le,fun _ => hv⟩
    · exact ⟨u,refl u,fun hd => (h hd).elim⟩
  let f : ℕ → P := Nat.rec ⟨p,start⟩ (fun n u => (step n u).choose)
  have decr (n : ℕ) : R (f (n+1)) (f n) := (step n (f n)).choose_spec.1
  have chain (m n : ℕ) (le : m ≤ n) : R (f n) (f m) := by
    induction n,le using Nat.le_induction with
    | base => exact refl _
    | succ n _ ih => exact trans _ _ _ (decr n) ih
  let G := {a | Positive M b ν a ∧ ∃ n, Stronger M ν (f n).val a}
  have mem (n : ℕ) : (f n).val ∈ G := ⟨(f n).property,n,refl _⟩
  refine ⟨G,⟨⟨_,mem 0⟩,fun _ h => h.1,?_,?_,?_⟩,mem 0⟩
  · rintro u ⟨hu,n,hn⟩ v hv h
    exact ⟨hv,n,trans _ ⟨u,hu⟩ ⟨v,hv⟩ hn h⟩
  · rintro u ⟨hu,n,hn⟩ v ⟨hv,m,hm⟩
    exact ⟨_,mem (max n m),trans _ _ ⟨u,hu⟩ (chain n _ (le_max_left n m)) hn,
      trans _ _ ⟨v,hv⟩ (chain m _ (le_max_right n m)) hm⟩
  · intro d hd
    obtain ⟨n,rfl⟩ := surj d
    exact ⟨_,mem (n+1),(step n (f n)).choose_spec.2 hd⟩

theorem generic_for_product [Countable M.obj] (laws : M.ZFC)
    (fair : FairProduct M k j x b ν)
    {i a : M.obj} (unit : Interval M i) (real : M.mem a i) :
    ∃ G, GroundFilter M b ν G ∧ x ∈ G := by
  have pr := fair.2.2.2.1
  obtain ⟨o,one,hi⟩ := unit
  have eq := laws.ext o (M.app ν x) (fun t => (one t).trans (pr.2.2.2.2.1 t).symm)
  have ha := (hi a).mp real
  have pos : M.app ν x ≠ M.empty := by
    intro h
    apply ha.2.1
    apply laws.ext
    intro t
    rw [← h,← eq]
    exact ⟨ha.2.2.1 t,fun ht => (laws.empty_spec t (eq.trans h ▸ ht)).elim⟩
  exact generic_below laws pr ⟨pr.1.2.1,pos⟩

#print axioms generic_for_product
end IU11121
