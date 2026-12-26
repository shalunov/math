import IU11121Language

/-! The internal two-test implication. Difference events are obtained by
an actual formula from the separation schema of the input ZFC model. -/
namespace IU11121
open IU16410
universe u
variable {M : Sets.{u}} {i b y c p d μ Q f : M.obj}

theorem difference (laws : M.ZFC) (a t : M.obj) : ∃ z, Diff M a t z := by
  obtain ⟨z,h⟩ := laws.separation (.imp (.mem 0 1) .bot) (fun _ => t) a
  exact ⟨z,h⟩

theorem split_null (laws : M.ZFC) {ν a t : M.obj}
    (prob : Probability M p d ν) (ha : M.mem a d) (ht : M.mem t d)
    (zero : M.app ν t = M.empty)
    (off : ∀ z, M.mem z d → Diff M a t z → M.app ν z = M.empty) :
    M.app ν a = M.empty := by
  obtain ⟨z,hz⟩ := difference laws a t
  obtain ⟨u,hu⟩ := difference laws a z
  obtain ⟨w,hw⟩ := difference laws t u
  have md := prob.1.2.2.1
  have mz := md a t z ha ht hz
  have mu := md a z u ha mz hu
  have mw := md t u w ht mu hw
  have hsub : M.sub u t := by
    intro x h
    have pair := (hu x).mp h
    exact Classical.byContradiction fun hn => pair.2 ((hz x).mpr ⟨pair.1,hn⟩)
  have part {r s v : M.obj} (hs : M.sub s r) (hv : Diff M r s v) :
      Disjoint M s v ∧ UnionOf M s v r := by
    refine ⟨fun x h k => ((hv x).mp k).2 h, ?_⟩
    intro x
    rw [hv x]
    constructor
    · intro h
      exact (Classical.em (M.mem x s)).imp_right (fun hn => ⟨h,hn⟩)
    · exact fun h => h.elim (hs x) And.left
  have add := prob.2.2.2.2.2.1
  have e := part hsub hw
  have e' := part (show M.sub z a from fun x h => ((hz x).mp h).1) hu
  have hu0 : M.app ν u = M.empty := by
    rcases add u w t mu mw e.1 e.2 with h|h|h
    · exact h.1
    · exact h.2.trans zero
    · exact (h.2.2.1 zero).elim
  have z0 := off z mz hz
  rcases add z u a mz mu e'.1 e'.2 with h|h|h
  · exact h.2.symm.trans hu0
  · exact h.2.symm.trans z0
  · exact (h.1 z0).elim

def GraphTests (S : Sets.{u}) (base B Y D ν k g : S.obj) : Prop :=
  (∀ a, S.mem a D → ¬ AE S base B ν (VerticalNull S Y k a) → Hit S base g a) ∧
  (∀ a, S.mem a D → AE S base B ν (VerticalNull S Y k a) →
    AE S base B ν (fun x => ¬ S.mem (S.ordered x (S.app g x)) a))

theorem internal_two_tests (laws : M.ZFC) (sy : Sigma M y c)
    (prod : Product M i b y c p d) (hf : M.Map f i y)
    (tests : GraphTests M i b y d μ Q f) : Realizes M i b y p d μ Q f := by
  refine ⟨hf, fun ρ => ⟨?_,?_⟩⟩
  · rintro ⟨prob,fst,off⟩
    refine ⟨prob,fst,?_⟩
    intro a ma null
    obtain ⟨s,ms,zs,out⟩ := tests.2 a ma null
    obtain ⟨t,ht,et⟩ := fst s ms
    have mt := prod.2.2.1 t ⟨s,y,ms,sy.2.1,ht⟩
    apply split_null laws prob ma mt (et.trans zs)
    intro z mz hz
    apply off z mz
    rintro ⟨x,hx,h⟩
    have both := (hz _).mp h
    exact out x hx (fun hxs => both.2 ((ht _).mpr
      ⟨x,M.app f x,hxs,(hf.2 x hx).1,rfl⟩)) both.1
  · rintro ⟨prob,fst,ac⟩
    refine ⟨prob,fst,fun a ma miss => ac a ma ?_⟩
    exact Classical.byContradiction (fun hn => miss (tests.1 a ma hn))

#print axioms internal_two_tests
end IU11121
