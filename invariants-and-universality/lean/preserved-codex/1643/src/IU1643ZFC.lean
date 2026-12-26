import IU1643Calculus

namespace InvariantsUniversality.FixedMoving.FOL
universe u v
noncomputable section
open T F

/-- Codes even families indexed by a small type in a larger universe. -/
def graph {K : Type v} [Small.{u} K] (i g : K → ZFSet.{u}) :=
  ZFSet.range (fun x => ZFSet.pair (i x) (g x))

theorem read_graph {K : Type v} [Small.{u} K] {i : K → ZFSet.{u}}
    (hi : Function.Injective i) (g : K → ZFSet.{u}) (x : K) :
    valAt (graph i g) (i x) = g x := by
  apply valAt_eq
  intro z
  simp only [graph, ZFSet.mem_range, ZFSet.pair_inj, hi.eq_iff]
  constructor
  · rintro ⟨_, rfl, h⟩
    exact h.symm
  · rintro rfl
    exact ⟨x, rfl, rfl⟩

def functionalAt (f x y : ℕ) : F :=
  all (iffF (mem (opair (v (x+1)) (v 0)) (v (f+1))) (eq (v 0) (v (y+1))))

theorem sat_functionalAt (e : Env.{u}) (f x y : ℕ) :
    sat e (functionalAt f x y) ↔ graphAt (e f) (e x) (e y) := by
  simp only [functionalAt,sat,sat_iff,opair,ev,push]
  exact Iff.rfl

/-- Axioms are open formulas, with parameters universally generalizable.
Separation and Collection have one instance for every formula with parameters.
The former plus Collection implies functional Replacement. -/
inductive ZFC : F → Prop where
  | ext : ZFC (imp (all (iffF (mem (v 0) (v 1)) (mem (v 0) (v 2)))) (eq (v 0) (v 1)))
  | empty : ZFC (neg (mem (v 0) nil))
  | insert : ZFC (iffF (mem (v 0) (ins (v 1) (v 2)))
                          (either (eq (v 0) (v 1)) (mem (v 0) (v 2))))
  | bigUnion : ZFC (iffF (mem (v 0) (T.union (v 1)))
                          (ex (both (mem (v 0) (v 2)) (mem (v 1) (v 0)))))
  | power : ZFC (iffF (mem (v 0) (pow (v 1)))
                      (all (imp (mem (v 0) (v 1)) (mem (v 0) (v 2)))))
  | infinity : ZFC (ex (both (mem nil (v 0))
                   (all (imp (mem (v 0) (v 1)) (mem (ins (v 0) (v 0)) (v 1))))))
  | foundation : ZFC (imp (neg (eq (v 0) nil)) (ex (both (mem (v 0) (v 1))
                 (all (imp (mem (v 0) (v 2)) (neg (mem (v 0) (v 1))))))))
  | separation (p : F) : ZFC (ex (all (iffF (mem (v 0) (v 1))
                    (both (mem (v 0) (v 2)) (p.sub (under skip))))))
  | collection (p : F) : ZFC (imp (all (imp (mem (v 0) (v 1)) (ex p)))
         (ex (all (imp (mem (v 0) (v 2))
           (ex (both (mem (v 0) (v 2)) (p.sub (under (under skip)))))))))
  | read : ZFC (imp (functionalAt 0 1 2) (eq (app (v 0) (v 1)) (v 2)))
  | default : ZFC (imp (neg (ex (functionalAt 1 2 0))) (eq (app (v 0) (v 1)) nil))
  | choice : ZFC (ex (all (imp (mem (v 0) (v 2)) (imp (neg (eq (v 0) nil))
                   (mem (app (v 1) (v 0)) (v 0))))))

theorem sat_zfc (p : F) (h : ZFC p) (e : Env.{u}) : sat e p := by
  classical
  cases h <;> simp only [sat_ex,sat_both,sat_either,sat_iff,sat_neg,sat_functionalAt,sat,ev,push]
  case ext => exact ZFSet.ext
  case empty => exact ZFSet.notMem_empty _
  case insert => exact ZFSet.mem_insert_iff
  case bigUnion => exact ZFSet.mem_sUnion
  case power => exact ZFSet.mem_powerset
  case infinity => exact ⟨ZFSet.omega, ZFSet.omega_zero, fun _ => ZFSet.omega_succ⟩
  case foundation =>
    intro h
    obtain ⟨x,hx,he⟩ := ZFSet.regularity _ h
    refine ⟨x,hx,fun y hy hy' => ZFSet.notMem_empty y ?_⟩
    rw [← he]
    exact ZFSet.mem_inter.mpr ⟨hy,hy'⟩
  case separation p =>
    refine ⟨ZFSet.sep (fun x => sat (push x e) p) (e 0), fun x => ?_⟩
    rw [sat_sub,env_under]
    exact ZFSet.mem_sep
  case collection p =>
    intro h
    let g (x : ↥(e 0)) := (h x.val x.property).choose
    refine ⟨ZFSet.range g,fun x hx => ⟨g ⟨x,hx⟩,ZFSet.mem_range_self _,?_⟩⟩
    rw [sat_sub,env_under,env_under]
    exact (h x hx).choose_spec
  case read => exact valAt_eq
  case default =>
    intro h
    exact dite_eq_right h
  case choice =>
    let i : ↥(e 0) → ZFSet.{u} := Subtype.val
    let g (x : ↥(e 0)) : ZFSet.{u} :=
      if h : x.val.Nonempty then h.choose else ∅
    refine ⟨graph i g, fun x hx h => ?_⟩
    have hn : x.Nonempty := (ZFSet.eq_empty_or_nonempty x).resolve_left h
    rw [show valAt (graph i g) x = g ⟨x,hx⟩ from read_graph (i := i) Subtype.val_injective g ⟨x,hx⟩]
    exact (show g ⟨x,hx⟩ = hn.choose from dite_eq_left hn) ▸ hn.choose_spec

theorem consistent : ¬ Proof ZFC bot :=
  fun h => sound sat_zfc h (fun _ => (∅ : ZFSet.{0}))

end
end InvariantsUniversality.FixedMoving.FOL
