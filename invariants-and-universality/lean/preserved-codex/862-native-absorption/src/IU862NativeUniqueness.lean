import IU862NativeNoFree
import IU862NativeIterationMarginal

/-! Model-countable completeness and the finite-prefix uniqueness
receiver for the printed determination-by-marginals lemma. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500

/-- If the union of an internally defined countable family of
U-small fibers is U-large, the least failure projects U to a
free ultrafilter. Unlike an enumeration of points, each fiber
here can be infinite and no functionality of P is used. -/
theorem countable_union_avoid {X U : M.obj} (u : Ultra M X U)
    (noFree : NoFreeOmega M) {P : N M → M.obj → Prop}
    (d : EnumDef M P) (small : ∀ i, Big M U fun x => ¬ P i x) :
    Big M U fun x => ∀ i, ¬ P i x := by
  have dc : D (base M) (CodeRange P) := by
    apply D.exN
    exact d (Num.norm (V.last (base M))) (V.root M).up
  rcases u.decide dc with h|h
  · obtain ⟨g,mg,e⟩ := shifted_index_graph d X
    obtain ⟨Q,q,b⟩ := push_along u mg
    exfalso
    apply noFree Q q
    intro p
    apply (big_pull u q mg b ((V.root M).eq (V.const p)).neg).mpr
    by_cases hp : M.mem p M.omega
    · let i : N M := ⟨p,hp⟩
      rcases casesN i with j|⟨n,j⟩
      · apply u.mono h
        intro x hx k eq
        obtain ⟨n,_,t⟩ := shifted_index_on_range d k
        have v : ShiftedIndex P x = i := N.ext ((e x hx).symm.trans eq)
        exact sn n (t.symm.trans (v.trans j))
      · apply u.combine h (small n)
        intro x hx k nk eq
        obtain ⟨t,ht,v⟩ := shifted_index_on_range d k
        have y : ShiftedIndex P x = i := N.ext ((e x hx).symm.trans eq)
        have e₁ := injS (v.symm.trans (y.trans j))
        exact nk (e₁ ▸ ht.1)
    · exact u.all fun x hx eq => hp (eq ▸ mg.2 x hx)
  · exact u.mono h fun x _ bad i ok => bad ⟨i,ok⟩

def CountablyComplete (M : Model.{u}) (_X U : M.obj) :=
  ∀ G, Maps M M.omega U G → Big M U (fun x => ∀ i : N M, M.mem x (read M G i.v))

theorem countably_complete_of_ad (ad : AD M) {X U : M.obj}
    (u : Ultra M X U) : CountablyComplete M X U := by
  intro G g
  let P := fun (i : N M) (x : M.obj) => ¬ M.mem x (read M G i.v)
  have d : EnumDef M P := fun i x => (x.mem ((V.const G).rd i.v)).neg
  have h := countable_union_avoid u (no_free_omega_of_ad ad) d (fun i =>
    ⟨_,g.2 _ i.ok,fun _ hx ne => ne hx⟩)
  exact u.mono h fun x _ k i => not_not.mp (k i)

def InitialLaw (M : Model.{u}) (U Q : M.obj) :=
  ∀ n : N M, Pushes M (Arrays M M.omega) U (Arrays M n.v) (read M Q n.v)
    (PrefixRestriction M n.v M.omega)

/-- The literal finite-prefix containment in the printed argument:
a single actual graph lists full sets at their actual varying
finite carriers, and the intersection of their full pullbacks
lies inside the original event on the countable array space. -/
def FullPrefixCover (M : Model.{u}) (Q A B : M.obj) :=
  (∃ Z, Maps M M.omega Z B) ∧
  (∀ n : N M, M.sub (read M B n.v) (Arrays M n.v) ∧ M.mem (read M B n.v) (read M Q n.v)) ∧
  ∀ x, M.mem x (Arrays M M.omega) →
    (∀ n : N M, M.mem (Restrict M n.v x) (read M B n.v)) → M.mem x A

def PrefixCoverage (M : Model.{u}) (R Q : M.obj) :=
  ∀ A, M.mem A R → ∃ B, FullPrefixCover M Q A B

/-- Internal separation gives each lifted test; replacement below
collects all of them into one internal graph. -/
def LiftTest (M : Model.{u}) (B : M.obj) (n : N M) :=
  collect M fun x => M.mem x (Arrays M M.omega) ∧
    M.mem (Restrict M n.v x) (read M B n.v)

theorem dLiftTest (B : M.obj) {Γ : Type u} {A : Ctx M Γ} {n : Γ → N M} {x : Γ → M.obj}
    (dn : Num A n) (vx : V A x) :
    D A (fun t => M.mem (x t) (Arrays M M.omega) ∧
      M.mem (Restrict M (n t).v (x t)) (read M B (n t).v)) :=
  (vx.mem (V.const _)).and ((vRestrict dn.v vx).mem ((V.const B).rd dn.v))

theorem liftTest_spec (B : M.obj) (n : N M) (x : M.obj) :
    M.mem x (LiftTest M B n) ↔ M.mem x (Arrays M M.omega) ∧
      M.mem (Restrict M n.v x) (read M B n.v) := by
  apply collect_spec
  obtain ⟨C,e⟩ := sep (Arrays M M.omega) (dLiftTest B (Num.const n) (V.root M))
  exact ⟨C,fun z => (e z).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩⟩

theorem vLiftTest (B : M.obj) {Γ : Type u} {A : Ctx M Γ} {n : Γ → N M} (dn : Num A n) :
    V A (fun t => LiftTest M B (n t)) := by
  apply V.spec (r:=fun t C => ∀ x, M.mem x C ↔ M.mem x (Arrays M M.omega) ∧
    M.mem (Restrict M (n t).v x) (read M B (n t).v))
  · apply D.all
    exact ((V.last _).mem (V.last A).up).iff (dLiftTest B dn.up.up (V.last _))
  · exact fun t C => ⟨fun h => M.ext _ _ fun z => (h z).trans (liftTest_spec B _ _).symm,
      by rintro rfl; exact liftTest_spec B _⟩

theorem liftTest_is_pullback (B : M.obj) (n : N M) :
    LiftTest M B n =
      inv M (Arrays M M.omega) (PrefixRestriction M n.v M.omega) (read M B n.v) := by
  apply M.ext
  intro x
  rw [liftTest_spec,inv_spec]
  apply and_congr_right
  intro hx
  rw [(prefixRestriction_map (nat_sub_omega n)).2 x hx]

def LiftedTestBank (M : Model.{u}) (B : M.obj) :=
  InternalGraph M M.omega (fun i => LiftTest M B (asN M i))

theorem liftedTestBank_graph (B : M.obj) :
    GraphOn M M.omega (LiftedTestBank M B) (fun i => LiftTest M B (asN M i)) :=
  internal_graph_spec (vLiftTest B (Num.norm (V.root M)))

theorem liftedTestBank_map {U Q A B : M.obj} (same : InitialLaw M U Q)
    (cover : FullPrefixCover M Q A B) :
    Maps M M.omega U (LiftedTestBank M B) := by
  apply maps_of_graph (liftedTestBank_graph B)
  intro i hi
  let n : N M := ⟨i,hi⟩
  have e := (same n _ (cover.2.1 n).1).mp (cover.2.1 n).2
  rw [← liftTest_is_pullback B n] at e
  change M.mem (LiftTest M B (asN M n.v)) U
  rwa [asN_v]

theorem full_of_prefix_cover {U Q A B : M.obj} (u : Ultra M (Arrays M M.omega) U)
    (complete : CountablyComplete M (Arrays M M.omega) U)
    (same : InitialLaw M U Q) (sub : M.sub A (Arrays M M.omega))
    (cover : FullPrefixCover M Q A B) : M.mem A U := by
  have h := complete _ (liftedTestBank_map same cover)
  apply (u.big_iff sub).mp
  apply u.mono h
  intro x hx g
  apply cover.2.2 x hx
  intro n
  have z := g n
  rw [at_read (liftedTestBank_graph B) n.ok,asN_v,liftTest_spec] at z
  exact z.2

/-- Same internal initial marginals determine the law once full events
have the actual countable finite-prefix cover. The proof deliberately
does not assert that these covers arise from arbitrary representation. -/
theorem finite_marginal_uniqueness_of_cover {R U Q : M.obj}
    (r : Ultra M (Arrays M M.omega) R) (u : Ultra M (Arrays M M.omega) U)
    (complete : CountablyComplete M (Arrays M M.omega) U)
    (same : InitialLaw M U Q) (cover : PrefixCoverage M R Q) : U = R := by
  have inc : M.sub R U := by
    intro A a
    obtain ⟨B,b⟩ := cover A a
    exact full_of_prefix_cover u complete same (r.sub a) b
  apply M.ext
  intro A
  refine ⟨fun a => ?_,inc A⟩
  rcases r.2.2.2.2 A (u.sub a) with k|⟨B,b,disj⟩
  · exact k
  · have e : M.sub M.empty (Arrays M M.omega) := fun x h => (M.empty_spec x h).elim
    have h := u.2.2.2.1 A B M.empty a (inc _ b) e
      (fun x xA xB => (disj x xB xA).elim)
    exact (u.bot h).elim

theorem finite_marginal_uniqueness_of_ad_cover (ad : AD M) {R U Q : M.obj}
    (r : Ultra M (Arrays M M.omega) R) (u : Ultra M (Arrays M M.omega) U)
    (same : InitialLaw M U Q) (cover : PrefixCoverage M R Q) : U = R :=
  finite_marginal_uniqueness_of_cover r u (countably_complete_of_ad ad u) same cover

end IU862.Native.Iteration
end
