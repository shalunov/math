import IU1083Provider

/-! Uniform finite cost for individual public instances. The tests below
are checked by reduction on each actual input sentence. No correctness
condition for unnamed formulas is left to the model. -/
noncomputable section
namespace IU1083.FO.Provider
open IU1082 IU1082.Conventional IUActualGroundForcing IUActualGroundForcing.Membership ZFSet
open Represented
variable {M : Z} {n : ℕ}

def depth : Formula → ℕ
  | .all a => depth a + 1
  | _ => 0

def body : Formula → Formula
  | .all a => body a
  | a => a

theorem expand (s : Formula) : Sentences.close (depth s) (body s) = s := by
  induction s <;> first | rfl | simp_all only [depth,body,Sentences.close]

theorem introAll (n : ℕ) (a : Formula) (v : List Z)
    (h : ∀ e : Env n, In M e → a.eval M (List.ofFn e ++ v)) :
    (Sentences.close n a).eval M v := by
  induction n generalizing v with
  | zero => simpa [Sentences.close] using h _ nilIn
  | succ n ih =>
    intro x hx
    apply ih
    intro e he
    have hm : In M (Fin.snoc e x : Env (n+1)) := by
      intro i
      cases i using Fin.lastCases with
      | last => simpa using hx
      | cast i => simpa using he i
    simpa only [List.ofFn_succ' (Fin.snoc e x : Env (n+1)),Fin.snoc_castSucc,
      Fin.snoc_last,List.concat_eq_append,List.append_assoc,List.singleton_append] using h _ hm

def Holds (s : Formula) : Prop := ∀ᶠ M in finiteZFC, s.Realize M []

theorem derive (s : Formula) (hs : s.Scoped 0)
    (h : ∀ᶠ M in finiteZFC, ∀ e : Env (depth s), In M e → (body s).eval M (List.ofFn e)) :
    Holds s := by
  filter_upwards [basic,baseFragment,h] with M b g k
  apply (realize_iff (Sentences.emptyOrder b.trans b.empty) g s hs).mpr
  rw [← expand s]
  apply introAll
  simpa using k

def position : Formula → ℕ
  | .ex (.all (.iff _ (.conj (.mem _ (.var i)) _))) => i - 2
  | _ => 0

def testOf : Formula → Formula
  | .ex (.all (.iff _ (.conj _ p))) => p
  | .imp (.ball _ (.ex (.conj p _))) _ => p
  | .imp (.ball _ (.ex p)) _ => p
  | p => p

def arg (e : Env n) (i : ℕ) := (List.ofFn e).getD i (∅ : Z)

theorem arg_mem {e : Env n} (he : In M e) {i : ℕ} (hi : i < n) : arg e i ∈ M := by
  obtain ⟨j,t⟩ := lookupId n i hi
  unfold arg
  rw [t]
  exact he j

def sepStack (e : Env (n+1)) := e 0 :: e 0 :: List.ofFn (Fin.tail e)

theorem sepLookup (n : ℕ) : Lookup (sepStack (n := n)) (n+2) := by
  rintro (_|_|i) hi
  · exact ⟨0,fun _ => rfl⟩
  · exact ⟨0,fun _ => rfl⟩
  · obtain ⟨j,h⟩ := lookupId n i (by omega)
    exact ⟨j.succ,fun e => h (Fin.tail e)⟩

theorem separation (s : Formula) (hs : s.Scoped 0)
    (hi : position (body s) < depth s)
    (hp : (testOf (body s)).Scoped (depth s + 2))
    (e : ∀ M : Z, ∀ v : Env (depth s), (body s).eval M (List.ofFn v) ↔
      ∃ t ∈ M, ∀ z ∈ M, z ∈ t ↔ z ∈ arg v (position (body s)) ∧
        (testOf (body s)).eval M (z :: z :: List.ofFn v)) : Holds s := by
  apply derive s hs
  filter_upwards [(Represented.formula _ hp (sepLookup _)).sep] with M k v hv
  apply (e M v).mpr
  have d := k v hv _ (arg_mem hv hi)
  simp only [sepStack,Fin.cons_zero,Fin.tail_cons] at d
  exact ⟨_,d,fun _ _ => mem_sep⟩

theorem replacement (s : Formula) (hs : s.Scoped 0)
    (hi : 0 < depth s)
    (hp : (testOf (body s)).Scoped (depth s + 2))
    (e : ∀ M : Z, ∀ v : Env (depth s), (body s).eval M (List.ofFn v) ↔
      (∀ x ∈ arg v 0, ∃ y ∈ M, (testOf (body s)).eval M (y :: x :: List.ofFn v) ∧
        ∀ z ∈ M, (testOf (body s)).eval M (z :: x :: List.ofFn v) → z = y) →
      ∃ t ∈ M, ∀ y ∈ M, y ∈ t ↔ ∃ x ∈ arg v 0, (testOf (body s)).eval M
        (y :: x :: List.ofFn v)) : Holds s := by
  apply derive s hs
  filter_upwards [replace_eval _ hp] with M k v hv
  exact (e M v).mpr (k v hv _ (arg_mem hv hi))

def collectTest : Formula → Formula
  | .imp (.ball _ (.ex p)) _ => p
  | p => p

theorem collection (s : Formula) (hs : s.Scoped 0)
    (hi : 0 < depth s)
    (hp : (collectTest (body s)).Scoped (depth s + 2))
    (e : ∀ M : Z, ∀ v : Env (depth s), (body s).eval M (List.ofFn v) ↔
      (∀ x ∈ arg v 0, ∃ y ∈ M, (collectTest (body s)).eval M (y :: x :: List.ofFn v)) →
      ∃ t ∈ M, ∀ x ∈ arg v 0, ∃ y ∈ t, (collectTest (body s)).eval M
        (y :: x :: List.ofFn v)) : Holds s := by
  apply derive s hs
  filter_upwards [(Represented.formula _ hp (lookupId _)).coll] with M k v hv
  apply (e M v).mpr
  obtain ⟨t,ht,h⟩ := k v hv _ (arg_mem hv hi)
  simp only [List.ofFn_cons] at h
  exact fun p => ⟨t,ht,fun x hx => h x hx (p x hx)⟩

end IU1083.FO.Provider
