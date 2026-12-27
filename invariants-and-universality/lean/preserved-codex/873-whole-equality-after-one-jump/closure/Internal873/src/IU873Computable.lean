import IU873Target
import J821Paste
/-! Boolean tests by actual IU823FO computations. Zero means acceptance. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU873.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 3800
variable {o f g : Fn M} {P Q : N M → Prop}


def Check (o : Fn M) (P : N M → Prop) :=
  ∃ a, Computes o a ∧ ∀ i, a i = 0 ↔ P i

theorem Check.congr (h : Check o P) (d : ∀ i, P i ↔ Q i) : Check o Q := by
  obtain ⟨a,t,e⟩ := h
  exact ⟨a,t,fun i => (e i).trans (d i)⟩

theorem Check.and (p : Check o P) (q : Check o Q) : Check o (fun i => P i ∧ Q i) := by
  obtain ⟨_,h,r⟩ := p
  obtain ⟨_,g,s⟩ := q
  refine ⟨_,h.ifz g (Computes.kon 1),fun i => ?_⟩
  by_cases t : P i <;> simp only [r,t,ite_true,ite_false,s,nz,true_and,false_and]

theorem Check.or (p : Check o P) (q : Check o Q) : Check o (fun i => P i ∨ Q i) := by
  obtain ⟨_,h,r⟩ := p
  obtain ⟨_,g,s⟩ := q
  refine ⟨_,h.ifz (Computes.kon 0) g,fun i => ?_⟩
  by_cases t : P i
  · simp [t,(r i).mpr t]
  · simp only [r,s,t,ite_false,false_or]

theorem Check.neg (p : Check o P) : Check o (fun i => ¬P i) := by
  obtain ⟨_,h,r⟩ := p
  refine ⟨_,h.ifz (Computes.kon 1) (Computes.kon 0),fun i => ?_⟩
  by_cases t : P i <;> simp [r,t,nz]

theorem Check.ne (p : Check o (fun i => f i = g i)) : Check o (fun i => f i ≠ g i) :=
  p.neg

theorem Check.le (h : Computes o f) (g' : Computes o g) : Check o (fun i => f i ≤ g i) :=
  ⟨_,h.cut g',fun _ => cut_le _ _⟩
theorem Check.lt (h : Computes o f) (g' : Computes o g) : Check o (fun i => f i < g i) :=
  (Check.le h.succ g').congr (fun _ => Sle)

theorem Check.eq (h : Computes o f) (g' : Computes o g) : Check o (fun i => f i = g i) :=
  ((Check.le h g').and (Check.le g' h)).congr
    (fun _ => ⟨fun t => anti t.1 t.2,by rintro e;rw [e];exact ⟨refl _,refl _⟩⟩)

theorem Check.all {R : N M → N M → Prop} (h : Computes o f)
    (r : Check o (fun t => R (lo t) (hi t))) :
    Check o (fun i => ∀ j, j < f i → R i j) := by
  obtain ⟨a,d,e⟩ := r
  let step := fun (i j v : N M) => if v = 0 then a (cp i j) else (1 : N M)
  have u : Computes o (fun i => iter 0 (step i) (f i)) := by
    open Computes in
      exact loop (s:=step) h (kon _) (ident.right.right.ifz
        (d.ap (ident.left.pair ident.right.left)) (kon 1))
  refine ⟨_,u,fun i => ?_⟩
  have st : Step (step i) := fun j v =>
    Num.cond (v.eq (Num.const 0)) ((FnV.fixed d.1).call ((Num.const i).cp j)) (Num.const 1)
  have aux (n : N M) : iter 0 (step i) n = 0 ↔ ∀ j, j < n → a (cp i j) = 0 := by
    apply D.ind (r:=fun n => iter 0 (step i) n = 0 ↔ ∀ j, j < n → a (cp i j) = 0) _ _ _ n
    · obtain ⟨v,w⟩ := d.1.repr
      unfold step;rw [w];fx
    · exact iff_of_true (iter_zero _ st) (fun j t => (lt0 j t).elim)
    intro j ih
    rw [iter_succ _ st]
    change (if iter 0 (step i) j = 0 then a (cp i j) else 1) = 0 ↔ _
    constructor
    · split
      next p =>
        intro t k l
        rcases ltS.mp l with rfl|l
        · exact t
        exact ih.mp p k l
      next => intro t;exact (nz t).elim
    intro t
    rw [ite_eq_left (ih.mpr (fun k v => t k (trans v (next _))))]
    exact t _ (next _)
  exact (aux _).trans (forall_congr' fun j => forall_congr' fun _ => by
    simpa only [lo_cp,hi_cp] using e (cp i j))

theorem Check.bex {R : N M → N M → Prop} (h : Computes o f)
    (r : Check o (fun t => R (lo t) (hi t))) :
    Check o (fun i => ∃ j, j < f i ∧ R i j) := by
  refine (Check.all (R:=fun i j => ¬R i j) h r.neg).neg.congr ?_
  intro i
  exact ⟨fun p => byContradiction (fun q => p (fun j l u => q ⟨j,l,u⟩)),fun ⟨j,l,u⟩ p => p j l u⟩

end IU873.Machine
