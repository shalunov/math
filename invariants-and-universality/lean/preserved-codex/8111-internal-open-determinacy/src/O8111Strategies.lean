import O8111Bound

/-! The strategies consult internal position and rank sets. They take the model-least appropriate move, with zero on all unused addresses. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {a b c : Γ → M.obj}
variable {O U G X α β : M.obj} {x y n d : N M} {p q : Plays M}

namespace Reach

structure Data (O X G : M.obj) : Prop where
  exact : ExactSeq M G
  region : ∀ x : N M, M.mem x.v X ↔ Won O x
  value : ∀ x : N M, read M G x.v = rank O x

theorem data_exists (O : M.obj) : ∃ X G, Data O X G := by
  obtain ⟨_,_,X,G,_,_,_,_,e,h⟩ := attractor O
  exact ⟨X,G,e,fun x => (h x).1,fun x => (h x).2.2.2.1⟩

def Drop (O X G : M.obj) (z d : N M) :=
  let x := cp 0 z
  let y := advance x d
  Valid x ∧ M.mem x.v X ∧ ¬Hit O x ∧ M.mem y.v X ∧
    M.mem (read M G y.v) (read M G x.v)

def Stay (X : M.obj) (z d : N M) :=
  let x := cp 1 z
  Valid x ∧ ¬ M.mem x.v X ∧ ¬ M.mem (advance x d).v X

theorem dropD (O X G : M.obj) (m : Num A i) (d : Num A j) :
    D A (fun a => Drop O X G (i a) (j a)) := by
  let z := (Num.const 0).cp m
  let y := advanceD z d
  exact (validD z).and ((z.v.mem (V.const X)).and ((hitD O z).neg.and
    ((y.v.mem (V.const X)).and (((V.const G).rd y.v).mem ((V.const G).rd z.v)))))

theorem stayD (X : M.obj) (m : Num A i) (d : Num A j) :
    D A (fun a => Stay X (i a) (j a)) := by
  let z := (Num.const 1).cp m
  exact (validD z).and ((z.v.mem (V.const X)).neg.and
    ((advanceD z d).v.mem (V.const X)).neg)

def opener (O X G : M.obj) (z : N M) := minim (Drop O X G z)
def blocker (X : M.obj) (z : N M) := minim (Stay X z)

theorem opener_in (O X G : M.obj) : Inside (opener O X G) := by
  let m := Num.norm (V.root M)
  exact graph_exists (minD (P:=fun t => Drop O X G (asN M t))
    (dropD O X G m.up (Num.norm (V.last _))))

theorem blocker_in (X : M.obj) : Inside (blocker X) := by
  let m := Num.norm (V.root M)
  exact graph_exists (minD (P:=fun t => Stay X (asN M t))
    (stayD X m.up (Num.norm (V.last _))))

theorem default_zero {P : N M → Prop} (e : ¬∃ i, P i) : minim P = 0 :=
  ((pick_iff 0 (Machine.Smallest P) 0).mpr
    (.inr ⟨rfl,fun ⟨i,a,_⟩ => e ⟨i,a.1⟩⟩)).symm

theorem opener_default (O X G : M.obj) (z : N M)
    (h : ¬(Valid (cp 0 z) ∧ M.mem (cp 0 z).v X ∧ ¬Hit O (cp 0 z))) :
    opener O X G z = 0 :=
  default_zero (fun ⟨_,v,a,b,_⟩ => h ⟨v,a,b⟩)

theorem blocker_default (X : M.obj) (z : N M)
    (h : ¬(Valid (cp 1 z) ∧ ¬M.mem (cp 1 z).v X)) : blocker X z = 0 :=
  default_zero (fun ⟨_,v,a,_⟩ => h ⟨v,a⟩)

theorem opener_least (a : Data O X G) (z : N M) (w : Won O (cp 0 z)) (t : ¬Hit O (cp 0 z)) :
    Machine.Smallest (Drop O X G z) (opener O X G z) := by
  apply min_spec (P:=Drop O X G z) (fun m => dropD _ _ _ (Num.const z) m)
  rcases force_lower w t with ⟨_,d,h,u⟩|⟨l,_⟩
  · refine ⟨d,(unfold_stage (rank_spec w).2.1).1,(a.region _).mpr w,t,
      (a.region _).mpr h,?_⟩
    rw [a.value,a.value]
    exact u
  exact (l (lo_cp _ _)).elim

theorem stay_out (v : Valid (cp 0 x)) (h : ¬Won O (cp 0 x)) (d : N M) :
    ¬ Won O (advance (cp 0 x) d) :=
  fun m => h (closed v (.inl ⟨lo_cp _ _,d,m⟩))

theorem blocker_least (a : Data O X G) (z : N M) (v : Valid (cp 1 z)) (h : ¬Won O (cp 1 z)) :
    Machine.Smallest (Stay X z) (blocker X z) := by
  apply min_spec (P:=Stay X z) (fun m => stayD X (Num.const z) m)
  apply not_not.mp
  intro miss
  apply h
  apply closed v
  refine .inr ⟨by rw [lo_cp]; exact nz,fun d => not_not.mp fun b => ?_⟩
  exact miss ⟨d,v,fun t => h ((a.region _).mp t),fun t => b ((a.region _).mp t)⟩

end Reach

end IU8111DC
