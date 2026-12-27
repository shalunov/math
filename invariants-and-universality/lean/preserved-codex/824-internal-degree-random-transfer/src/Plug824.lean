import Copies824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {A L : Lists M} {c : Context M}
theorem plug_valid (d : valid A) (e : valid L) : valid (plug h A L) := by
  refine ⟨?_,?_⟩
  · intro S sub ne
    obtain ⟨U,s,u⟩ := sectionIn h (zero h) S
    obtain ⟨V,t,v⟩ := sectionIn h (one h) S
    have o := (numbers h).1
    by_cases z : U ≠ M.empty
    · obtain ⟨i,a,b⟩ := d.1 U s z
      refine ⟨_,(u _).mp a,?_⟩
      intro j m l
      obtain ⟨k,j,rfl⟩ := decompose h j
      simp only [deps,plug,Game.edges2,lift_iff] at l
      have q : k = zero h ∧ deps A i j := by unfold deps; grind
      rw [q.1] at m
      exact b _ ((u _).mpr m) q.2
    have nz : ∀ i, ¬ Holds M S (pair h (zero h) i) :=
      fun _ a => z (h.ne_empty ((u _).mpr a))
    by_cases p : V ≠ M.empty
    · obtain ⟨i,a,b⟩ := copy_wf h e.1 V t p
      refine ⟨_,(v _).mp a,?_⟩
      intro j m l
      obtain ⟨k,j,rfl⟩ := decompose h j
      have g : k ≠ zero h := fun k0 => nz j (k0 ▸ m)
      simp only [deps,plug,Game.edges2,lift_iff] at l
      have q : k = one h ∧ (copies h L.pos i j ∨ copies h L.neg i j) := by grind
      rw [q.1] at m
      apply b j ((v _).mpr m)
      rcases q.2 with ⟨a,b,c,l,r,g⟩|⟨a,b,c,l,r,g⟩
      · exact ⟨a,b,c,l,r,.inl g⟩
      · exact ⟨a,b,c,l,r,.inr g⟩
    obtain ⟨x,b⟩ := h.inhabited_of_ne ne
    refine ⟨⟨_,sub x b⟩,b,?_⟩
    intro j m l
    obtain ⟨a,i,q⟩ := decompose h ⟨x,sub x b⟩
    obtain ⟨k,j,rfl⟩ := decompose h j
    rw [q] at l
    simp only [deps,plug,Game.edges2,lift_iff] at l
    have t' : k = zero h ∨ k = one h := by grind
    rcases t' with rfl|rfl
    · exact nz _ m
    · exact p (h.ne_empty ((v _).mpr m))
  · intro i
    obtain ⟨k,t,m⟩ := copy_func h e.2 i
    refine ⟨_,⟨k,t,rfl⟩,?_⟩
    rintro _ ⟨l,u,rfl⟩
    rw [m _ u]

theorem any_channel (a i : O M) (v : O M → Prop) :
    any (fun j k => k = pair h a j) v i ↔ v (pair h a i) :=
  ⟨fun ⟨_,e,t⟩ => e ▸ t,fun t => ⟨_,rfl,t⟩⟩

theorem any_feed (R : Wire M) (a b i : O M) (T : Wire M) (v : O M → Prop) :
    any (feed h R b T) v (pair h a i) ↔
      any R (fun k => any T v (pair h b (pair h a k))) i := by
  rw [feed,any_comp,any_copy]
  refine exists_congr fun k => and_congr Iff.rfl ?_
  simp only [any_comp,any_channel]

theorem plug_base {U : c.B.obj} (r : reads (plug h A L) c U) :
    ∃ V, reads A c V ∧ valAt c V = fun i => valAt c U (pair h (zero h) i) := by
  obtain ⟨V,v,e⟩ := partition h c U (zero h)
  refine ⟨V,⟨v,?_⟩,e⟩
  rw [e]
  intro i
  exact (r.2 (pair h (zero h) i)).trans (by
    simp only [plug]
    unfold Game.edges2
    simp only [any_union,any_row,any_tile,(numbers h).1,false_and,true_and,or_false])
end Brief824.Degree
