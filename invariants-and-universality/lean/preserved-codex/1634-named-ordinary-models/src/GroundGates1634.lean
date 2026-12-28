import GateReading1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i q d e r J T F X A D O H : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H}

def OpenGate (C : Comparison P O H) (X F J : ZFSet.{u}) :=
  ∀ {i A q d e r}, d ⊆ b →
    (pair (pair i A) (GData q d e r) ∈ O ↔
      i ∈ c ∧ A ∈ atoms b ∧ GData q d e r ∈ X ∧ Admits C F J i A q d)

structure SignedStage (C : Comparison P O H) (X F J : ZFSet.{u}) : Prop where
  raw : RawSpace P X
  stamp : F ∈ M
  inject : Injects (prod b b) b F
  book : Book P J
  one : O ∈ M
  two : H ∈ M
  rule : OpenGate C X F J
  edges : H = edgeBook P J X

include B in
theorem open_gate_exists (v : Levels M l a b c t) (k : RawSpace P X)
    (fm : F ∈ M) (jm : J ∈ M) (hm : H ∈ M) :
    ∃ O ∈ M, ∀ C : Comparison P O H, OpenGate C X F J := by
  have u := B.space
  have cm := v.third.1
  have bm := v.second.1
  have z := B.transitive B.nat omega_zero
  have m := atoms_in u bm z
  let N := prod (prod c (insert ∅ (atoms b))) (insert ∅ X)
  have nm : N ∈ M := u.prod (u.prod cm (insert_in u z m)) (insert_in u z k.mem)
  have marker (i) (j : i ∈ c) : signalAt i ∈ N :=
    pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨j,mem_insert _ _⟩,mem_insert _ _⟩
  obtain ⟨V,p⟩ := u.power nm
  obtain ⟨T,tm,scope⟩ := scoped_exists B bm cm v.first.1 k p.1 hm
  let R := relation V N (Incidence P J X T F)
  have rm : R ∈ M := gate_rule_in B cm bm P.locked.order_mem tm
    (early_in B bm cm jm k true) (early_in B bm cm jm k false) k.mem fm
    (graph_field B k.mem bm .vertices) p.1 nm
  obtain ⟨O,om,sub,r⟩ := B.prefix_recursion cm v.third.2.1.2.1.1 nm marker p rm
  refine ⟨O,om,?_⟩
  intro C i A q d e s db
  have ic (t : pair (pair i A) (GData q d e s) ∈ O) : i ∈ c :=
    (pair_mem_prod.mp (pair_mem_prod.mp (sub t)).1).1
  by_cases j : i ∈ c
  · obtain ⟨D,dm,l,f⟩ := r i j
    have clock : Scope C i D T := fun t => (scope D dm i j t).trans (prior_eq B l t)
    rw [f A (GData q d e s) (pair_ne_null _ _)]
    have a := gate_read B (F := F) (J := J) (A := A) (q := q) (e := e) (r := s)
      k cm bm v.second.2.1.2.1.1 (fun _ => clock) db
    constructor
    · exact fun h => a.mp (rel_mem.mp h.2).2.2
    intro h
    have n : pair (pair i A) (GData q d e s) ∈ N := pair_mem_prod.mpr
      ⟨pair_mem_prod.mpr ⟨j,mem_insert_of_mem _ h.2.1⟩,mem_insert_of_mem _ h.2.2.1⟩
    exact ⟨n,rel_mem.mpr ⟨dm,n,a.mpr h⟩⟩
  exact iff_of_false (fun e => j (ic e)) (fun e => j e.1)

include B in
theorem signed_stage (v : Levels M l a b c t) (P : Plain M a b c) :
    ∃ O H X F J, ∃ C : Comparison P O H, SignedStage C X F J := by
  obtain ⟨X,k⟩ := raw_space B v P
  obtain ⟨J,j⟩ := book_exists B v P
  have u := (v.steps B).2.2.base
  obtain ⟨F,m,f⟩ := u.bound
  have h := edge_book_in B u.mem v.third.1 j.mem k u
  obtain ⟨O,o,r⟩ := open_gate_exists B v k m j.mem h
  obtain ⟨C⟩ := comparison_exists B v P o h
  exact ⟨_,_,_,_,_,C,k,m,f,j,o,h,r C,rfl⟩

end IU1634.Internal
