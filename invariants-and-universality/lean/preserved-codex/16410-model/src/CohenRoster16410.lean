import CohenPoset16410

/-! Count and enumerate all nice names in the actual ground. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.GenericPair
open ZFCModel
universe u
variable (E : GenericPair.{u})

theorem build_roster (sz : E.Size) (cp : E.ground.CountablePower E.ground.K) :
    ∃ f, E.Roster f := by
  let M := E.ground
  obtain ⟨P,hP,size⟩ := sz
  obtain ⟨S,hS⟩ := M.cut (M.power P) (push M.omega (M.env P))
    (fun s => M.AtMost (s 0) (s 1) ∧
      ∀ p q, M.mem p (s 0) → M.mem q (s 0) →
        (∃ r, M.mem r (s 2) ∧ M.sub p r ∧ M.sub q r) → p = q) (by sets16410)
  change ∀ d, M.mem d S ↔ M.mem d (M.power P) ∧ M.AtMost d M.omega ∧
    ∀ p q, M.mem p d → M.mem q d → (∃ r, M.mem r P ∧ M.sub p r ∧ M.sub q r) → p = q at hS
  have exactly (d : M.obj) : M.mem d S ↔ E.Antichain d ∧ M.AtMost d M.omega := by
    rw [hS,M.laws.power_spec]
    constructor
    · rintro ⟨s,b,h⟩
      refine ⟨⟨fun p hp => (hP _).mp (s p hp),?_⟩,b⟩
      rintro p q hp hq ⟨r,hr,u,v⟩
      exact h _ _ hp hq ⟨_,(hP _).mpr hr,u,v⟩
    · rintro ⟨⟨s,h⟩,b⟩
      refine ⟨fun p hp => (hP _).mpr (s p hp),b,?_⟩
      rintro p q hp hq ⟨r,hr,u,v⟩
      exact h _ _ hp hq ⟨_,(hP _).mp hr,u,v⟩
  obtain ⟨T,hT⟩ := M.map_space M.omega S
  have nice (τ : M.obj) : M.mem τ T ↔ E.Nice τ := by
    rw [hT]
    constructor
    · exact fun h => ⟨_,h,fun n hn => (exactly _).mp (h.2 _ hn).1⟩
    · rintro ⟨a,h,e⟩
      exact ⟨h.1,fun n hn => ⟨(exactly _).mpr (e n hn),(h.2 _ hn).2⟩⟩
  have low := countable_family M.laws.K_spec.1 cp (small_of_equinum size)
    (S := S) fun d hd => ⟨(M.laws.power_spec _ _).mp ((hS d).mp hd).1,((hS d).mp hd).2.1⟩
  have upper := sequence_mono cp low (F := T) fun f h => (hT f).mp h
  have empty : M.mem M.empty S := by
    apply (exactly _).mpr
    exact ⟨⟨fun x hx => (M.laws.empty_spec x hx).elim,fun x _ hx => (M.laws.empty_spec x hx).elim⟩,
      sub_bound (fun x hx => (M.laws.empty_spec x hx).elim)⟩
  obtain ⟨R,hR⟩ := M.relate M.omega S (M.env M.empty) (fun s => s 1 = s 2) (by sets16410)
  obtain ⟨t,ht,_⟩ := select hR (fun _ _ => ⟨M.empty,empty,rfl⟩)
  obtain ⟨f,hf,o⟩ := onto_of_small upper ⟨t,(hT _).mpr ht⟩
  exact ⟨f,T,nice,hf,o⟩

end IU16410.GenericPair
