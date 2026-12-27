import D8111Projection

/-! The strict transitive order of the simultaneous splitting tests.
This is an internal partial order coded by a real, common to all plays.
The stages are exactly the intersections over its strict predecessors.
This avoids choosing ordinal notations for the individual sections. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

variable {r : Real M} {q w l : N M}
def StableBelow (r : Real M) (X : M.obj) :=
  ∀ a b, Next r a b → readN X a → readN X b
def Under (r : Real M) (a b : N M) :=
  ∀ X : M.obj, StableBelow r X → readN X a → readN X b
def Earlier (r : Real M) (a b : N M) :=
  ∃ i, Next r a i ∧ Under r i b

theorem underD (d : RV A x) (u : Num A i) (v : Num A j) :
    D A (fun t => Under (x t) (i t) (j t)) := by
  apply D.all
  let X := V.last A
  apply D.imp _ ((u.up.v.mem X).imp (v.up.v.mem X))
  apply D.allN; apply D.allN
  let s := (Num.norm (V.last A.up)).up
  let t := Num.norm (V.last A.up.up)
  exact (nextD d.up.up.up s t).imp ((s.v.mem X.up.up).imp (t.v.mem X.up.up))

theorem earlierD (d : RV A x) (u : Num A i) (v : Num A j) :
    D A (fun t => Earlier (x t) (i t) (j t)) := by
  apply D.exN
  let s := Num.norm (V.last A)
  exact (nextD d.up u.up s).and (underD d.up s v.up)

theorem Under.refl (r : Real M) (a : N M) : Under r a a := fun _ _ => id
theorem Under.trans (a : Under r q w) (b : Under r w l) : Under r q l :=
  fun X h t => b X h (a X h t)
theorem under_next (t : Next r q w) : Under r q w := fun _ h => h _ _ t
theorem Earlier.under (a : Earlier r q w) : Under r q w := by
  obtain ⟨_,e,v⟩ := a
  exact (under_next e).trans v
theorem Earlier.trans (a : Earlier r q w) (b : Earlier r w l) : Earlier r q l := by
  obtain ⟨i,e,v⟩ := a
  exact ⟨i,e,v.trans b.under⟩

theorem Under.elim (a : Under r q w) : w = q ∨ Earlier r q w := by
  obtain ⟨X,d⟩ := internal_set (P:=fun j => j = q ∨ Earlier r q j)
    (let n := Num.norm (V.root M)
     (n.eq (Num.const _)).or (earlierD (RV.const _) (Num.const _) n))
  have h : StableBelow r X := by
    intro i j e t
    apply (d j).mpr
    have m : Earlier r i j := ⟨_,e,Under.refl _ _⟩
    rcases (d i).mp t with rfl|b
    · exact .inr m
    exact .inr (b.trans m)
  exact (d w).mp (a X h ((d q).mpr (.inl rfl)))

theorem earlier_order (t : Thin r) : InductiveOrder (Earlier r) := by
  intro X d n
  suffices ∀ j, Under r n j → readN X j from this n (Under.refl _ _)
  apply (uniform_bound t).induct (P:=fun i => ∀ j, Under r i j → readN X j) _ _ n
  · unfold Internal
    apply D.allN
    let m := Num.norm (V.last (base M))
    exact (underD (RV.const r) (Num.norm (V.root M)).up m).imp (m.v.mem (V.const X))
  intro a ih j p
  rcases p.elim with rfl|⟨i,b,c⟩
  · apply d
    rintro _ ⟨i,b,c⟩
    exact ih i b _ c
  exact ih i b j c

theorem earlier_irrefl (t : Thin r) (i : N M) : ¬Earlier r i i := by
  apply (earlier_order t).induct (P:=fun a => ¬ Earlier r a a) _ _ i
  · let n := Num.norm (V.root M)
    exact (earlierD (RV.const r) n n).neg
  exact fun a ih p => ih a p p

theorem stage_inter (r : Real M) (z : M.obj) (a w : N M) :
    stageAt r z a w ↔ Feasible r z w ∧ ∀ i, Earlier r a i → survives r z i w := by
  constructor
  · rintro ⟨m,v⟩
    refine ⟨m,?_⟩
    rintro b ⟨i,h,k⟩
    obtain ⟨X,e⟩ := internal_set (P:=fun u => survives r z u w)
      (survivesD (RV.const r) (V.const z) (Num.norm (V.root M)) (Num.const w))
    have d : StableBelow r X := fun u j p b =>
      (e j).mpr (((derivative_eq _ _).mp ((e u).mp b)).1.2 j p)
    exact (e b).mp (k X d ((e i).mpr (v i h)))
  exact fun ⟨m,v⟩ => ⟨m,fun i d => v i ⟨i,d,Under.refl _ _⟩⟩

theorem common_rank (t : Thin r) :
    ∃ W : Real M, (∀ a b, Mark W a b ↔ Earlier r a b) ∧
      InductiveOrder (Mark W) ∧ (∀ a, ¬ Mark W a a) ∧
      (∀ a b c, Mark W a b → Mark W b c → Mark W a c) ∧
      ∀ (p : Plays M) (a w : N M), stageAt r (addr p) a w ↔
        Feasible r (addr p) w ∧ ∀ i, Mark W a i → deriv (stageAt r (addr p) i) w := by
  let n := Num.norm (V.root M)
  obtain ⟨W,e⟩ := mark_set (Earlier r) (earlierD (RV.const r) n.lo n.hi)
  have eq : Mark W = Earlier r := funext fun a => funext fun b => propext (e a b)
  refine ⟨W,e,?_⟩
  rw [eq]
  refine ⟨earlier_order t,earlier_irrefl t,fun _ _ _ => Earlier.trans,fun p a w => ?_⟩
  exact (stage_inter r (addr p) a w).trans (and_congr_right fun _ =>
    forall_congr' fun i => imp_congr_right fun _ => derivative_eq i w)

end IU8111DC
