import IU4101ADRecoding
import IU823Codes

open IU16410 IU823FO IU823FO.Machine Classical
noncomputable section
namespace IU4101InternalEnumeration
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500

local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj :=
  IU4101ADRecoding.membership M

def Unbounded (S : M.obj) :=
  ∀ i : N M, ∃ j : N M, i ≤ j ∧ M.mem j.v S

private def seek (S : M.obj) (i : N M) :=
  pick 0 (Smallest (fun j : N M => i ≤ j ∧ M.mem j.v S))

private theorem seek_code {S : Γ → M.obj} (dS : V A S) {i : Γ → N M} (di : Num A i) :
    Num A (fun a => seek (S a) (i a)) := by
  unfold seek Smallest
  apply Num.pick
  let j := Num.norm (V.last A)
  let k := Num.norm (V.last A.up)
  exact ((di.up.le j).and (j.v.mem dS.up)).and (D.allN
    ((k.lt j.up).imp ((di.up.up.le k).and (k.v.mem dS.up.up)).neg))

private theorem seek_spec {S : M.obj} (u : Unbounded S) (i : N M) :
    Smallest (fun j : N M => i ≤ j ∧ M.mem j.v S) (seek S i) := by
  let j := Num.norm (V.root M)
  obtain ⟨n,hn⟩ := least (((Num.const i).le j).and (j.v.mem (V.const S))) (u i)
  have e : seek S i = n := pick_spec hn (fun _ h => h.eq hn)
  rwa [e]

/-- The actual internal increasing enumeration. On unbounded internal
    subsets it enumerates exactly the original set in the same model. -/
def enum (S : M.obj) := iter (seek S 0) (fun _ k => seek S (IU823FO.S k))

theorem enum_code {S : Γ → M.obj} (dS : V A S) {i : Γ → N M} (di : Num A i) :
    Num A (fun a => enum (S a) (i a)) := by
  unfold enum
  exact Num.iter (seek_code dS (Num.const 0)) di (seek_code dS.up.up (Num.norm (V.last A.up)).s)

theorem enum_inside (S : M.obj) : Inside (enum S) :=
  graph_exists (enum_code (V.const S) (Num.norm (V.root M)))

private theorem enZero (S : M.obj) : enum S 0 = seek S 0 :=
  iter_zero _ fun _ d => seek_code (V.const S) d.s

private theorem enSucc (S : M.obj) (i : N M) : enum S (IU823FO.S i) = seek S (IU823FO.S (enum S i)) :=
  iter_succ _ (fun _ d => seek_code (V.const S) d.s) i

theorem enum_mem {S : M.obj} (h : Unbounded S) (n : N M) : M.mem (enum S n).v S := by
  obtain rfl|⟨i,rfl⟩ := casesN n
  · rw [enZero]
    exact (seek_spec h 0).1.2
  · rw [enSucc]
    exact (seek_spec h _).1.2

theorem enum_step {S : M.obj} (h : Unbounded S) (n : N M) :
    enum S n < enum S (IU823FO.S n) := by
  rw [enSucc]
  exact Sle.mp (seek_spec h _).1.1

theorem enum_above {S : M.obj} (h : Unbounded S) (n : N M) : n ≤ enum S n := by
  apply D.ind (r:=fun n => n ≤ enum S n) _ (zle _) _ n
  · let i := Num.norm (V.root M)
    exact i.le (enum_code (V.const S) i)
  · intro j e
    exact ll (monoS e) (Sle.mpr (enum_step h j))

theorem enum_strict {S : M.obj} (h : Unbounded S) {i j : N M} (l : i < j) :
    enum S i < enum S j := by
  apply D.ind (r:=fun j => ∀ i : N M, i < j → enum S i < enum S j) _ _ _ j i l
  · apply D.allN
    let j := Num.norm (V.root M).up
    let i := Num.norm (V.last (base M))
    exact (i.lt j).imp ((enum_code (V.const S) i).lt (enum_code (V.const S) j))
  · exact fun _ e => (lt0 _ e).elim
  · intro j e i hi
    rcases ltS.mp hi with rfl|l
    · exact enum_step h i
    · exact IU823FO.trans (e i l) (enum_step h j)

theorem enum_onto {S : M.obj} (h : Unbounded S) {x : N M} (hx : M.mem x.v S) :
    ∃ n : N M, enum S n = x := by
  let j := Num.norm (V.root M)
  obtain ⟨n,nl,np⟩ := least (P:=fun n : N M => x ≤ enum S n) ((Num.const x).le (enum_code (V.const S) j))
    ⟨x,enum_above h x⟩
  have minimal {i j : N M} (spec : Smallest (fun k : N M => i ≤ k ∧ M.mem k.v S) j)
      (p : i ≤ x) : j ≤ x := (total x j).elim
    (fun q => q.elim (fun e => Or.inl e.symm) (fun e => (spec.2 x e ⟨p,hx⟩).elim))
    (fun e => Or.inr e)
  refine ⟨n,anti ?_ nl⟩
  obtain rfl|⟨k,rfl⟩ := casesN n
  · rw [enZero]
    exact minimal (seek_spec h _) (zle _)
  · have lt : enum S k < x := (total x (enum S k)).resolve_left (np k (next k))
    rw [enSucc]
    exact minimal (seek_spec h _) (Sle.mpr lt)

theorem enum_injective {S : M.obj} (h : Unbounded S) {i j : N M} (e : enum S i = enum S j) :
    i = j :=
  anti ((total i j).resolve_right (fun u => ne_of_lt (enum_strict h u) e.symm))
    ((total j i).resolve_right (fun u => ne_of_lt (enum_strict h u) e))

/-- Genuine model graph into the unchanged internal subset; both
    injectivity and coverage are proved, not separately assumed. -/
theorem actual_enumeration {S : M.obj} (hs : M.sub S M.omega) (h : Unbounded S) :
    ∃ f, IU4102.graph f (IU4102.el M.omega) (IU4102.el S) ∧
      (∀ x y z, IU4102.val f x z → IU4102.val f y z → x = y) ∧
      ∀ z, M.mem z S → ∃ x, IU4102.val f x z := by
  let f := graphOf (enum S)
  have e := (enum_inside S).graph
  have t (x y : M.obj) : IU4102.val f x y ↔ ∃ i : N M, i.v = x ∧ (enum S i).v = y := by
    rw [IU4101ADRecoding.val_iff]
    change M.mem (M.ordered x y) f ↔ _
    rw [e]
    exact exists_congr (fun i => ⟨fun k => by
      obtain ⟨a,b⟩ := op_inj k
      exact ⟨a.symm,b.symm⟩,by rintro ⟨rfl,rfl⟩; rfl⟩)
  refine ⟨f,⟨?_,?_⟩,?_,?_⟩
  · intro p hp
    obtain ⟨i,rfl⟩ := (e p).mp hp
    exact ⟨i.v,(enum S i).v,i.ok,enum_mem h i,(IU4101ADRecoding.pair_iff _ _ _).mpr rfl⟩
  · intro x hx
    let i : N M := ⟨x,hx⟩
    refine ⟨(enum S i).v,fun z => (t x z).trans ?_⟩
    exact ⟨fun ⟨j,a,b⟩ => b.symm.trans (congrArg (fun k : N M => (enum S k).v) (N.ext a)),
      fun y => ⟨i,rfl,y.symm⟩⟩
  · intro x y z v e
    obtain ⟨i,ix,iz⟩ := (t x z).mp v
    obtain ⟨j,jy,jz⟩ := (t y z).mp e
    exact ix.symm.trans ((congrArg N.v (enum_injective h (N.ext (iz.trans jz.symm)))).trans jy)
  · intro z hz
    let x : N M := ⟨z,hs _ hz⟩
    obtain ⟨j,hj⟩ := enum_onto h (x:=x) hz
    exact ⟨j.v,(t _ _).mpr ⟨j,rfl,congrArg N.v hj⟩⟩

end IU4101InternalEnumeration
