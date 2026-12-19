module
public import Bands8
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Local
variable {n m k : ℕ} {α : Type} {U : Set (α → ℂ)}

theorem tail_tuple {y : α → Space (m+1)} (hy : Tuple U y) :
    Tuple U (fun a => tail (y a)) := fun i => hy i.succ

theorem tail_cube {y : Space (m+1)} (hy : cube y) : cube (tail y) := fun i => hy i.succ

theorem cube_put {t : ℝ} {y : Space m} (ht : t ∈ Ioo (0:ℝ) 1) (hy : cube y) :
    cube (put t y) := by
  intro i
  cases i using Fin.cases with
  | zero => rw [first_put]; exact ht
  | succ i => simp only [put,Fin.cons_succ]; exact hy i

theorem cube_term {y : α → Space m} (hy : Tuple U y) : Pred U (fun a => cube (y a)) :=
  Form.all _ fun i => (lt (lit 0) (hy i)).conj (lt (hy i) (lit 1))

theorem product {x y : α → ℝ} (hx : Term U x) (hy : Term U y) :
    Term U (fun a => x a * y a) := by simpa only [Term,Complex.ofReal_mul] using hx.mul hy

theorem blend_form {S : Set (Space m)} {g h : Space m → ℝ} (hg : Graph S g) (hh : Graph S h)
    {x : α → Space m} {t y : α → ℝ} (hx : Tuple U x) (ht : Term U t) (hy : Term U y) :
    Pred U (fun a => x a ∈ S ∧ blend (g (x a)) (h (x a)) (t a) = y a) := by
  let Q := fun a u v => (x a ∈ S ∧ g (x a) = u) ∧ (x a ∈ S ∧ h (x a) = v) ∧ blend u v (t a) = y a
  have hp : Pred U (fun a => ∃ u v, Q a u v) := by
    apply exR (fun a u => ∃ v, Q a u v)
    apply exR (fun (a : α × Point 1) v => Q a.1 (readV a.2 0) v)
    have x' := wv (wv hx 1) 1
    have u := wc (read_tuple U 1 0) 1
    have v := read_tuple (extra U 1) 1 0
    exact (hg x' u).conj ((hh x' v).conj (eq (add u (product (wc (wc ht 1) 1) (sub v u)))
      (wc (wc hy 1) 1)))
  apply hp.congr
  intro a
  constructor
  · rintro ⟨_,_,⟨hs,rfl⟩,⟨_,rfl⟩,e⟩
    exact ⟨hs,e⟩
  exact fun q => ⟨_,_,⟨q.1,rfl⟩,⟨q.1,rfl⟩,q.2⟩

structure Chart (n m : ℕ) where
  S : Set (Space n)
  base : Def S
  q : ℕ
  f : Space n → Space q → Space m
  graph : ∀ {α : Type} {U : Set (α → ℂ)} {r : α → Space n} {v : α → Space q} {y : α → Space m},
    Tuple U r → Tuple U v → Tuple U y →
      Pred U (fun a => (cube (v a) ∧ r a ∈ S) ∧ f (r a) (v a) = y a)
  vertical : ∀ r ∈ S, ContinuousOn (f r) {v | cube v}
  horizontal : ∀ v, cube v → ContinuousOn (fun r => f r v) S

namespace Chart
variable (C : Chart n m) {A : Set (Space m)} {g h : Space m → ℝ}

def Hits (r : Space n) (y : Space m) := r ∈ C.S ∧ ∃ v, cube v ∧ C.f r v = y

def Into (A : Set (Space m)) := ∀ r ∈ C.S, ∀ v, cube v → C.f r v ∈ A

def extendFn (g h : Space m → ℝ) (r : Space n) (v : Space (C.q+1)) :=
  let x := C.f r (tail v)
  put (blend (g x) (h x) (v 0)) x

theorem extend_graph (hc : C.Into A) (hg : Graph A g) (hh : Graph A h)
    {r : α → Space n} {v : α → Space (C.q+1)} {y : α → Space (m+1)}
    (hr : Tuple U r) (hv : Tuple U v) (hy : Tuple U y) :
    Pred U (fun a => (cube (v a) ∧ r a ∈ C.S) ∧ C.extendFn g h (r a) (v a) = y a) := by
  apply ((cube_term hv).conj ((C.graph hr (tail_tuple hv) (tail_tuple hy)).conj
    (blend_form hg hh (tail_tuple hy) (hv 0) (hy 0)))).congr
  intro a
  constructor
  · rintro ⟨ht,⟨⟨_,hs⟩,he⟩,_,hb⟩
    refine ⟨⟨ht,hs⟩,?_⟩
    unfold extendFn
    dsimp only
    rw [he,hb]
    exact Fin.cons_self_tail _
  rintro ⟨⟨ht,hs⟩,he⟩
  have e : C.f (r a) (tail (v a)) = tail (y a) := by rw [← he,extendFn]; exact (unput ..).symm
  refine ⟨ht,⟨⟨tail_cube ht,hs⟩,e⟩,e ▸ hc _ hs _ (tail_cube ht),?_⟩
  rw [← e,← he,extendFn]
  exact (first_put ..).symm

theorem cont_extend {X : Type} [TopologicalSpace X] {T : Set X}
    {x : X → Space m} {s : X → ℝ} (hG : ContinuousOn g A) (hH : ContinuousOn h A)
    (hx : ContinuousOn x T) (hm : MapsTo x T A) (hs : ContinuousOn s T) :
    ContinuousOn (fun a => put (blend (g (x a)) (h (x a)) (s a)) (x a)) T :=
  ContinuousOn.finCons (X := fun _ : Fin (m+1) => ℝ)
    ((hG.comp hx hm).add (hs.mul ((hH.comp hx hm).sub (hG.comp hx hm)))) hx

def extend (hc : C.Into A) (hg : Graph A g) (hh : Graph A h)
    (hG : ContinuousOn g A) (hH : ContinuousOn h A) : Chart n (m+1) where
  S := C.S
  base := C.base
  q := C.q+1
  f := C.extendFn g h
  graph := fun hr hv hy => C.extend_graph hc hg hh hr hv hy
  vertical r hr := cont_extend hG hH
    ((C.vertical r hr).comp (show ContinuousOn (tail (n := C.q)) _ from
      (continuous_pi fun i => continuous_apply i.succ).continuousOn) (fun _ h => tail_cube h))
    (fun _ h => hc r hr _ (tail_cube h)) (continuous_apply 0).continuousOn
  horizontal _v hv := cont_extend hG hH (C.horizontal _ (tail_cube hv))
    (fun _ h => hc _ h _ (tail_cube hv)) continuousOn_const

theorem extend_hits (hc : C.Into A) (hg : Graph A g) (hh : Graph A h)
    (hG : ContinuousOn g A) (hH : ContinuousOn h A) (r : Space n) (y : Space (m+1)) :
    (C.extend hc hg hh hG hH).Hits r y ↔
      C.Hits r (tail y) ∧ between (g (tail y)) (h (tail y)) (y 0) := by
  constructor
  · rintro ⟨hs,v,hv,rfl⟩
    change cube v at hv
    change C.Hits _ (tail (C.extendFn g h r v)) ∧ between (g (tail (C.extendFn g h r v)))
      (h (tail (C.extendFn g h r v))) (C.extendFn g h r v 0)
    simp only [extendFn,unput,first_put]
    exact ⟨⟨hs,tail v,tail_cube hv,rfl⟩,v (0 : Fin (C.q+1)),hv (0 : Fin (C.q+1)),rfl⟩
  rintro ⟨⟨hs,v,hv,e⟩,t,ht,he⟩
  refine ⟨hs,put t v,cube_put ht hv,?_⟩
  change C.extendFn g h r (put t v) = y
  simp only [extendFn,unput,first_put,e,he]
  exact Fin.cons_self_tail _

end Chart
end EAC.ResultI.Count.HP.Local
end
