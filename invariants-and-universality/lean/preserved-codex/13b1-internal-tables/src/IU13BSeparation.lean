import IU13BStageSets

/-! Separation with free parameters. The public realization theorem
for closed sentences has no parameters. Here the assignment includes a
name and a check-name graph, before the generic has been chosen. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IUActualGroundForcing.Membership
variable {M : Z} (P : InternalForcing M) (B : ModelsGround M)
include P B

theorem term_value {v : List Z} (h : Params M v)
    (t : Membership.Term) (k : t.Scoped v.length) :
    t.eval v ∈ M ∧ ∀ z ∈ M, t.Denotes M v z ↔ z = t.eval v := by
  induction t with
  | var j =>
    have a : j < v.length := of_decide_eq_true k
    simp only [Membership.Term.Denotes,Membership.Term.eval,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem a,Option.getD_some,Option.some.injEq]
    exact ⟨h _ (List.getElem_mem _), fun _ _ => eq_comm⟩
  | pair t u i j =>
    obtain ⟨k,l⟩ := Bool.and_eq_true_iff.mp k
    obtain ⟨a,f⟩ := i k
    obtain ⟨b,g⟩ := j l
    refine ⟨(B.checkFragment P).pair a b,fun z hz => ?_⟩
    rw [Membership.Term.Denotes,Membership.Term.eval,← BaseFormula.ordered_iff P hz]
    constructor
    · rintro ⟨x,hx,y,hy,fx,gy,r⟩
      rwa [← (f _ hx).mp fx,← (g _ hy).mp gy]
    · exact fun r => ⟨_,a,_,b,(f _ a).mpr rfl,(g _ b).mpr rfl,r⟩

omit P B in
theorem cons {v : List Z} (h : Params M v) {x : Z} (hx : x ∈ M) : Params M (x :: v) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | k
  · exact hx
  · exact h _ k

theorem interpreted {v : List Z} (h : Params M v) (φ : Formula) (k : φ.Scoped v.length) :
    φ.Realize M v ↔ φ.eval M v := by
  induction φ generalizing v with
  | eq a b | mem a b =>
    obtain ⟨u,l⟩ := Bool.and_eq_true_iff.mp k
    obtain ⟨ha,x⟩ := term_value P B h _ u
    obtain ⟨hb,y⟩ := term_value P B h _ l
    rw [Formula.Realize,Formula.eval]
    constructor
    · rintro ⟨i,hi,j,hj,e,f,r⟩
      rwa [← (x _ hi).mp e,← (y _ hj).mp f]
    · exact fun r => ⟨_,ha,_,hb,(x _ ha).mpr rfl,(y _ hb).mpr rfl,r⟩
  | conj _ _ i j | disj _ _ i j | imp _ _ i j | iff _ _ i j =>
    obtain ⟨u,l⟩ := Bool.and_eq_true_iff.mp k
    rw [Formula.Realize,Formula.eval,i h u,j h l]
  | neg _ i => rw [Formula.Realize,Formula.eval,i h k]
  | all _ i =>
    rw [Formula.Realize,Formula.eval]
    exact forall_congr' fun z => imp_congr_ctx Iff.rfl fun hz => i (cons h hz) k
  | ex _ i =>
    rw [Formula.Realize,Formula.eval]
    exact exists_congr fun z => and_congr_right fun hz => i (cons h hz) k
  | ball t a i =>
    obtain ⟨u,l⟩ := Bool.and_eq_true_iff.mp k
    obtain ⟨ht,r⟩ := term_value P B h _ u
    rw [Formula.Realize,Formula.eval]
    constructor
    · rintro ⟨w,hw,e,d⟩ z hz
      obtain rfl := (r w hw).mp e
      have m := P.down ht hz
      exact (i (cons h m) l).mp (d _ m hz)
    · exact fun d => ⟨_,ht,(r _ ht).mpr rfl,fun z m hz => (i (cons h m) l).mpr (d _ hz)⟩
  | bex t a i =>
    obtain ⟨u,l⟩ := Bool.and_eq_true_iff.mp k
    obtain ⟨ht,r⟩ := term_value P B h _ u
    rw [Formula.Realize,Formula.eval]
    constructor
    · rintro ⟨w,hw,e,z,m,hz,d⟩
      obtain rfl := (r w hw).mp e
      exact ⟨_,hz,(i (cons h m) l).mp d⟩
    · rintro ⟨z,hz,d⟩
      have m := P.down ht hz
      exact ⟨_,ht,(r _ ht).mpr rfl,_,m,hz,(i (cons h m) l).mpr d⟩

theorem cut (sep : Separates M) (v : List Z) (h : Params M v)
    (φ : Formula) (k : φ.Scoped (v.length+1)) {A : Z} (m : A ∈ M) :
    DecisionFormula.Separate M A (fun x => φ.eval M (x :: v)) := by
  obtain ⟨D,d,p⟩ := sep v h φ k _ m
  exact ⟨_,d,fun x hx => (p x hx).trans (and_congr_right fun _ =>
    interpreted P B (cons h hx) _ k)⟩

end IU13B.Factor
