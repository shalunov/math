import RR.ModelStage
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

open Computes IU8114.Finite
open IU823FO.Machine (least Smallest)
variable {o a b : Fn M} {t l c : N M}

theorem choose_check {P : N M → N M → Prop}
    (h : Check o (fun i => P (lo i) (hi i))) (all : ∀ i, ∃ j, P i j) :
    ∃ f : Fn M, Computes o f ∧ ∀ i, P i (f i) := by
  have e (i : N M) : ∃ j, Smallest (P i) j := by
    have d : Check o (P i) := by
      simpa only [lo_cp,hi_cp] using h.pre ((kon i).pair ident)
    exact least (d.localPred (Num.norm (V.root M))) (all i)
  let f := fun i => (e i).choose
  have g (i) : Smallest (P i) (f i) := (e i).choose_spec
  refine ⟨f,Computes.search h ?_,fun i => (g i).1⟩
  intro i
  simp only [lo_cp,hi_cp,zero_test,ne_eq]
  exact g i

def Codes (x y : Real M) (e : N M) := ∀ i, bit y i = 1 ↔ Halts x (cp e i)

theorem settles (h : Codes x y e) (i : N M) : ∃ s, bitAt x e s i = bit y i := by
  by_cases a : bit y i = 1
  · obtain ⟨t,l⟩ := (h _).mp a
    exact ⟨S t,by rw [bitAt,ite_eq_left (show Found x (cp e i) (S t) from ⟨t,next _,l⟩),a]⟩
  have p : ¬Found x (cp e i) 0 := fun ⟨t,l,_⟩ => lt0 t l
  refine ⟨0,?_⟩
  rw [bitAt,ite_eq_right p]
  exact (ite_eq_right (fun z => a (bit_one.mpr z))).symm

theorem settles_mono (h : Codes x y e) (u : bitAt x e s i = bit y i) (b : s ≤ t) :
    bitAt x e t i = bit y i := by
  by_cases a : Found x (cp e i) t
  · obtain ⟨j,_,q⟩ := id a
    rw [bitAt,ite_eq_left a,(h i).mpr ⟨j,q⟩]
  have d : ¬Found x (cp e i) s := fun ⟨j,l,q⟩ => a ⟨j,tll l b,q⟩
  rw [bitAt,ite_eq_right d] at u
  rw [bitAt,ite_eq_right a,u]

def Ready (x y r : Real M) (e c k s : N M) :=
  ∀ i, i < S (S k) → ∃ t, t < s ∧
    (Verified y t ∧ Row t c i (bit r i)) ∧
    ∀ j, j < t → bitAt x e s j = bit y j

theorem ready_check (a : TLe x y) (v : TLe r y) (e c : N M) :
    Check (bit y) (fun p => Ready x y r e c (lo p) (hi p)) := by
  unfold Ready
  apply checkEvery _ ident.left.succ.succ
  apply checkSome _ ident.left.right
  apply Check.both ((verifiedPC y ident.right).both
    (rowPC ident.right (kon c) ident.left.right (Computes.ap v ident.left.right)))
  apply checkEvery _ ident.right
  exact Check.eq (Computes.trans a (bitPC e ident.left.left.left.right ident.right))
    ((Computes.self (bitIn y)).ap ident.right)

theorem ready (a : TLe x y) (h : Codes x y e) (v : TLe r y)
    (w : Implements y c (bit r)) :
    ∃ f : Fn M, Computes (bit y) f ∧ ∀ k, Ready x y r e c k (f k) := by
  apply choose_check (ready_check a v e c)
  intro k
  obtain ⟨f,b,g⟩ := choose_check (P:=fun i t => Verified y t ∧ Row t c i (bit r i))
    ((verifiedPC y ident.right).both
      (rowPC ident.right (kon c) ident.left (Computes.ap v ident.left))) (w.gives)
  obtain ⟨m,l⟩ := finite_bound b.1 (S (S k))
  obtain ⟨d,u,t⟩ := choose_check (o:=bit y) (P:=fun i s => bitAt x e s i = bit y i)
    (Check.eq (Computes.trans a (bitPC e ident.right ident.left))
      ((Computes.self (bitIn y)).ap ident.left)) (settles h)
  obtain ⟨n,p⟩ := finite_bound u.1 m
  refine ⟨S (plus m n),fun i hi => ⟨f i,ltS.mpr (ll (l i hi) (leP _ _)),g i,?_⟩⟩
  intro j hj
  exact settles_mono h (t j) (ll (p j (tll hj (l i hi))) (ll (leQ _ _) (.inr (next _))))

theorem ready_predicts (h : Codes x y e) (w : Implements y c (bit r))
    (u : Ready x y r e c k s) (b : s ≤ m) :
    ∀ i, i < S (S k) → guess x e c (cp m i) = bit r i := by
  intro i l
  obtain ⟨t,v,⟨a,d⟩,g⟩ := u i l
  exact stable w (tll v b) a d (fun j y => settles_mono h (g j y) b)

end RR.Internal
