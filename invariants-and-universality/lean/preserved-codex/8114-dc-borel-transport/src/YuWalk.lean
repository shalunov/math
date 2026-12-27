import YuGenerators

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

variable {F : N M → Real M → Real M} {r s : Γ → Real M} {t n : N M} {u v : Real M}

theorem equalD (x : RV A r) (y : RV A s) : D A (fun z => r z = s z) :=
  (x.v.eq y.v).congr (fun _ => ⟨Real.ext,congrArg Real.v⟩)

def letter (t n : N M) := lo (pop t n)
theorem letterD (w : Num A i) (n : Num A j) : Num A (fun z => letter (i z) (j z)) :=
  (w.iter (s:=fun _ _ b => hi b) n (Num.norm (V.last _)).hi).lo

def Walk (F : N M → Real M → Real M) (t n : N M) (x W : Real M) :=
  rowReal W 0 = x ∧ ∀ i, i < n → rowReal W (S i) = F (letter t i) (rowReal W i)

theorem walkD (d : Fields F) (w : Num A i) (n : Num A j) (x : RV A r) (y : RV A s) :
    D A (fun z => Walk F (i z) (j z) (r z) (s z)) := by
  apply D.and (equalD (rowRealD y (Num.const _)) x)
  apply D.allN
  let a := Num.norm (V.last A)
  exact (a.lt n.up).imp (equalD (rowRealD y.up a.s) (d (letterD w.up a) (rowRealD y.up a)))

theorem walk_exists (d : Fields F) (t : N M) (u : Real M) (n : N M) :
    ∃ W, Walk F t n u W := by
  apply D.ind (r:=fun j => ∃ W, Walk F t j u W) _ _ _ n
  · apply D.exR
    exact walkD d (Num.const _) (Num.norm (V.root M)).up (RV.const _) (RV.view (V.last _))
  · obtain ⟨W,h⟩ := pack_real (F:=fun _ => u) (fun _ => RV.const _)
    exact ⟨W,h 0,fun i l => (lt0 _ l).elim⟩
  rintro m ⟨W,b,c⟩
  let y := F (letter t m) (rowReal W m)
  let Q := fun i => if i ≤ m then rowReal W i else y
  have q : ListIn Q := by
    intro Γ A i a
    unfold RV Q
    simp only [apply_ite Real.v]
    exact V.ite (a.le (Num.const _)) (rowRealD (RV.const _) a).v (V.const _)
  obtain ⟨H,h⟩ := pack_real q
  have l (i) (e : i ≤ m) : rowReal H i = rowReal W i := (h _).trans (ite_eq_left e)
  refine ⟨H,(l _ (zle _)).trans b,fun i e => ?_⟩
  rw [l _ (ltS.mp e)]
  rcases ltS.mp e with rfl|a
  · exact (h _).trans (ite_eq_right (fun j => ir _ (Sle.mp j)))
  rw [l _ (Sle.mpr a)]; exact c i a

theorem Walk.unique {X Y : Real M} (a : Walk F t n u X) (b : Walk F t n u Y) :
    rowReal X n = rowReal Y n := by
  have h (k) : k ≤ n → rowReal X k = rowReal Y k := by
    apply D.ind (r:=fun j => j ≤ n → rowReal X j = rowReal Y j) _ _ _ k
    · let m := Num.norm (V.root M)
      exact (m.le (Num.const _)).imp (equalD (rowRealD (RV.const _) m) (rowRealD (RV.const _) m))
    · exact fun _ => a.1.trans b.1.symm
    intro j ih p
    rw [a.2 j (Sle.mp p),b.2 j (Sle.mp p),ih (le_of_lt (Sle.mp p))]
  exact h _ (refl _)

def endpoint (F : N M → Real M → Real M) (t n : N M) (x : Real M) (a : M.obj) :=
  ∃ W, Walk F t n x W ∧ (rowReal W n).v = a
def act (F : N M → Real M → Real M) (t n : N M) (x : Real M) :=
  view M (pick x.v (endpoint F t n x))

theorem actD (d : Fields F) (w : Num A i) (n : Num A j) (x : RV A r) :
    RV A (fun z => act F (i z) (j z) (r z)) := by
  apply RV.view
  apply V.pick (r:=fun z => endpoint F (i z) (j z) (r z)) x.v
  apply D.exR
  let W := RV.view (V.last A.up)
  exact (walkD d w.up.up n.up.up x.up.up W).and ((rowRealD W n.up.up).v.eq (V.last A).up)

theorem Walk.eval {W : Real M} (h : Walk F t n u W) : act F t n u = rowReal W n := by
  have e : pick u.v (endpoint F t n u) = (rowReal W n).v := by
    apply pick_spec (p:=endpoint F t n u) ⟨W,h,rfl⟩
    rintro _ ⟨Z,k,rfl⟩
    exact congrArg Real.v (k.unique h)
  rw [act,e,view_eq]

theorem act_zero (d : Fields F) (t : N M) (x : Real M) : act F t 0 x = x := by
  obtain ⟨_,v⟩ := walk_exists d t x 0
  exact v.eval.trans v.1

theorem act_succ (d : Fields F) (t n : N M) (x : Real M) :
    act F t (S n) x = F (letter t n) (act F t n x) := by
  obtain ⟨W,v⟩ := walk_exists d t x (S n)
  have u : Walk F t n x W := ⟨v.1,fun i c => v.2 i (trans c (next _))⟩
  rw [v.eval,u.eval,v.2 n (next _)]

theorem act_prepend (d : Fields F) (i t n : N M) (x : Real M) :
    act F (cp i t) (S n) x = act F t n (F i x) := by
  apply D.ind (r:=fun j => act F (cp i t) (S j) x = act F t j (F i x)) _ _ _ n
  · let a := Num.norm (V.root M)
    exact equalD (actD d (Num.const _) a.s (RV.const _)) (actD d (Num.const _) a (RV.const _))
  · rw [act_succ d,act_zero d,act_zero d,letter,pop,
      iter_zero _ (s:=fun _ y => hi y) (fun _ v => v.hi),lo_cp]
  intro j h
  rw [act_succ d _ (S j),h,act_succ d t j,letter,pop_shift,hi_cp]
  rfl

end IU8114.Transport
