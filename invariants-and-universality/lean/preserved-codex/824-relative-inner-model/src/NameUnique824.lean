import NameTests824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {p i k x y t u : M.obj}
include h
theorem act_ne (z : action M p k x y t) : k ≠ M.empty := by
  intro e
  change k = number M 0 at e
  subst k
  rcases z with ⟨m,_⟩|⟨m,_⟩|⟨m,_⟩ <;> have := number_inj h m <;> contradiction

theorem act_unique (z : action M p k x y t) (w : action M p k x y u) : t = u := by
  rcases z with ⟨rfl,rfl⟩|⟨rfl,d⟩|⟨rfl,o,X,c,s,rfl,l,_,_,d⟩
  · simp [action,tag_eq h] at w
    exact w.symm
  · simp [action,tag_eq h] at w
    exact h.ext _ _ fun x => (d _).trans (w _).symm
  · simp only [action,tag_eq h] at w
    rcases w with ⟨e,_⟩|⟨e,_⟩|⟨_,_,Y,b,r,q,v,_,_,z⟩
    · contradiction
    · contradiction
    obtain ⟨rfl,rfl⟩ := h.ordered_inj q
    obtain rfl := level_unique h p x o X Y l v
    exact h.ext _ _ fun a => (d a).trans (z a).symm

theorem names_unique (v : denotes M p i t) (g : denotes M p i u) : t = u := by
  obtain ⟨D,n,r,e⟩ := v
  let bad := fun m => ∃ j a b, entry M D m j a ∧ denotes M p j b ∧ a ≠ b
  let q := someQ (someQ (someQ (both (F.entryF 4 3 2 1)
    (both (F.denotesF 5 6 7 2 0) (neg (.eq 1 0))))))
  let s := push D (push M.omega (push M.empty fun _ => p))
  obtain ⟨S,d⟩ := h.separation q s M.omega
  have a : ∀ m, M.mem m S ↔ nat M m ∧ bad m := by
    intro m
    rw [d]
    have z := fun j x y => F.denotes_ok h (push y (push x (push j (push m s)))) 5 6 7 2 0 rfl rfl
    simp only [q,some_ok,both_ok,F.entry_ok h _,z,neg_ok,eq_ok,push,s,nat,bad,Ne]
  apply Classical.byContradiction
  intro b
  obtain ⟨m,w,f⟩ := h.foundation S (h.ne_empty ((a n).mpr ⟨(r _ _ _ e).1,i,t,u,e,g,b⟩))
  obtain ⟨nm,j,x,y,v,⟨B,l,z,q⟩,ne⟩ := (a _).mp w
  have ih : ∀ i x y, previous M D m i x → previous M B l i y → x = y := by
    rintro i x y ⟨k,g,c⟩ ⟨d,_,t⟩
    exact Classical.byContradiction fun no => f k g ((a k).mpr
      ⟨h.lt_nat nm g,_,_,_,c,⟨_,_,z,t⟩,no⟩)
  apply ne
  rcases (r _ _ _ v).2.2 with ⟨_,p1⟩|⟨k,o,b,c,r1,s1,p1,p2,q1,q2,x1⟩ <;>
    rcases (z _ _ _ q).2.2 with ⟨_,p3⟩|⟨d,g,h1,h2,r2,s2,p3,p4,q3,q4,x2⟩
  · exact (pack_inj h p1 p3).2
  · exact False.elim (act_ne h x2 (pack_inj h p3 p1).1)
  · exact False.elim (act_ne h x1 (pack_inj h p1 p3).1)
  · obtain ⟨rfl,rfl⟩ := pack_inj h p1 p3
    obtain ⟨rfl,rfl⟩ := pack_inj h p2 p4
    obtain rfl := ih _ _ _ q1 q3
    obtain rfl := ih _ _ _ q2 q4
    exact act_unique h x1 x2
end Brief824.Relative
