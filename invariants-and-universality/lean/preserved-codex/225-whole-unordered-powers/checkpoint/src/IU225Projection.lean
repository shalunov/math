import IU225GraphClient
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Necessity
open IU225.Avoid IU225.Shuffle IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {A B : ListCode M} {a b c d E F H Z : M.obj} {q x y z i j : N M}

open IU225.AEToFull

/-- One internal bound for an internally finite family of internally
finite heads. No transfer of finite cardinality to external naturals. -/
theorem headBound {L : M.obj} (fin : IU222FO.FiniteIn M L)
    (members : ∀ s, M.mem s L → IU222FO.FiniteIn M s) :
    ∃ n : N M, ∀ s, M.mem s L → ∀ i, Has s i → i < n := by
  have one (s) (hs : M.mem s L) : ∃ n : N M, ∀ i, Has s i → i < n := by
    obtain ⟨n,e,h⟩ := members s hs
    refine ⟨reach M e n,fun i hi => ?_⟩
    obtain ⟨j,hj,eq⟩ := (h i.v).mp hi
    have b := (reach_spec e n).2 j hj
    rw [val,eq,asN_v] at b
    exact b
  obtain ⟨m,e,h⟩ := fin
  have all : m ≤ m → ∃ n : N M, ∀ j, j < m → ∀ i, Has (read M e j.v) i → i < n := by
    apply D.ind (r:=fun t => t ≤ m → ∃ n : N M, ∀ j, j < t → ∀ i,
      Has (read M e j.v) i → i < n) _ _ _ m
    · unfold Has; fd
    · exact fun _ => ⟨0,fun j hj => (lt0 _ hj).elim⟩
    intro t ih ht
    have b := Sle.mp ht
    obtain ⟨n,u⟩ := ih (le_of_lt b)
    obtain ⟨p,v⟩ := one (read M e t.v) ((h _).mpr ⟨t,b,rfl⟩)
    refine ⟨plus n p,fun j hj i hi => ?_⟩
    rcases ltS.mp hj with l|l
    · subst j; exact tll (v i hi) (leQ _ _)
    · exact tll (u j l i hi) (leP _ _)
  obtain ⟨n,u⟩ := all (refl m)
  refine ⟨n,fun s hs => ?_⟩
  obtain ⟨j,hj,rfl⟩ := (h _).mp hs
  exact u j hj

/-- The exact support at each actual degree on the native stripe chart. -/
theorem rootsExact {r : Real M} (v : Draw A r a) (t : Real M) :
    IU222FO.Exact M (nativeSites A) (roots A a (degree t)) (nativeBases A)
      (stripeDraw A r) (degree t) := by
  intro z
  by_cases hz : M.mem z M.omega
  · let i : N M := ⟨z,hz⟩
    change Has (roots A a (degree t)) i ↔ M.mem i.v (nativeSites A) ∧
      IU222FO.Cone M (IU222FO.X M (nativeBases A) (stripeDraw A r) i.v) (degree t)
    rw [roots_spec,native_sites_spec,asN_v,and_iff_right i.ok]
    apply and_congr_right
    intro hi
    rw [stripeX A r i hi,v.2 i hi,sample]
    constructor
    · rintro ⟨u,h,e⟩
      exact ⟨t,rfl,(sameDegree h).trans (under_degree.mp e)⟩
    · rintro ⟨u,h,e⟩
      exact ⟨_,rfl,under_degree.mpr (e.trans (sameDegree h))⟩
  exact ⟨fun u => (hz (roots_sub A a _ _ u)).elim,
    fun u => (hz ((native_sites_spec A z).mp u.1).1).elim⟩

/-- The single-output projection uses only the one-element instance
of the simultaneous finite-output decomposition. -/
theorem project_one (h : IU222FO.Unordered M)
    (g : IU222FO.FiniteOutput M (nativeSites A) F) :
    ∃ L K Z, IU222FO.Fixed M (nativeSites A) L K Z ∧
      IU222FO.Typical M (nativeSites A) (fun t =>
        IU222FO.Partition M (nativeSites A) (nativeBases A) F L K Z t) := by
  let J := IU222FO.single M M.empty
  let T := IU222FO.array M J (fun _ => F)
  have k : M.mem M.empty J := IU222FO.single_mem.mpr rfl
  have e (i) (hi : M.mem i J) : read M T i = F :=
    IU222FO.array_read (IU222FO.array_spec (V.const F)) hi
  have d : RV (base M) (fun i => A.baseAt (lo (asN M i))) := by
    unfold ListCode.baseAt
    exact RV.view ((V.const A.bases).rd ((Num.norm (V.root M)).lo.v))
  obtain ⟨L,K,Z,f,p⟩ := h (nativeSites A) J (nativeBases A) T
    ⟨nativeNumbering A,native_numbered A⟩
    (IU222FO.finite_countable (IU222FO.single_fin M M.empty))
    (IU222FO.rows_rowsOf d) (fun i hi => by rw [e i hi]; exact g)
  refine ⟨_,_,_,f _ k,p.imp ?_⟩
  intro r _ u
  simpa only [e _ k] using u _ k

end IU225.Necessity
