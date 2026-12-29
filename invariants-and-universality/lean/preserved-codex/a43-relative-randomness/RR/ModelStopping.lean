import RR.ModelRatio
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Reading
variable {a r' : Real M} {U : Real M} {b t d L : N M} {P Q : Real M → Prop}

variable {mode : Bool}

theorem fork (p : Region M P) (q : Local L P) (a : Real M)
    (h : ∀ x, Agree a x m → At mode U P b L x (S m)) : At mode U P b L a m := by
  obtain ⟨r,g,z⟩ := Exit.bit_split a m 0 (.inl rfl)
  obtain ⟨s,u,o⟩ := Exit.bit_split a m 1 (.inr rfl)
  obtain ⟨j,l,v,t⟩ := h r g
  obtain ⟨k,l',v',t'⟩ := h s u
  have e := ll v (leP j k)
  have f := ll l (leP j k)
  refine ⟨plus j k,f,ll (le_of_lt (next _)) e,?_⟩
  rw [split e g u z o (leftR _ _) (leftL _ _),split e g u z o p (q.upward f)]
  exact add (later p q l v t (leP _ _)) (later p q l' v' t' (leQ _ _))

def Clear (F : N M → Real M → Prop) (a : Real M) (m : N M) :=
  ∀ i, i < m → ¬F i a

theorem clearD {F : N M → Real M → Prop} {u : Γ → N M} {z : Γ → Real M}
    (d : ChoiceDef M F) (a : RV A z) (m : Num A u) :
    D A (fun q => Clear F (z q) (u q)) := by
  apply D.allN
  let i := Num.norm (V.last A)
  exact (i.lt m.up).imp (d i a.up).neg

/-- Prefix stopping. The height, paths, stages and all cardinal
inequalities refer to M. Siblings can have different witnessing levels. -/
theorem stopping (p : Region M P) (q : Local L P)
    {F : N M → Real M → Prop} (d : ChoiceDef M F) (l : ∀ i, Local i (F i))
    (hit : ∀ m a, F m a → At mode U P b L a m)
    (endp : ∀ a, Clear F a L → At mode U P b L a L) :
    ∃ n, L ≤ n ∧ Ratio mode b (size (leftIn U n) n) (size P n) := by
  have w (k : N M) : ∀ m a, plus m k = L → Clear F a m → At mode U P b L a m := by
    apply D.ind (r:=fun k => ∀ m a, plus m k = L → Clear F a m → At mode U P b L a m)
      _ _ _ k
    · apply D.allN;apply allR
      let i := (Num.norm (V.root M)).up.up
      let m := (Num.norm (V.last (base M))).up
      let a := RV.view (V.last (base M).up)
      exact ((m.add i).eq (Num.const _)).imp
        ((clearD d a m).imp (atD mode U p b L a m))
    · intro m a e
      rw [p0] at e
      subst m
      exact endp a
    intro j ih m a e r
    by_cases c : F m a
    · exact hit m a c
    apply fork p q
    intro x v
    apply ih
    · rwa [ps,← sp] at e
    intro i t h
    have z : F i a := l i x a (fun i' g => (v i' (tll g (ltS.mp t))).symm) h
    rcases ltS.mp t with rfl|u
    · exact c z
    exact r _ u z
  obtain ⟨n,h,_,t⟩ := w L 0 (Listing.blank M) (by rw [comm,p0]) (fun i l => (lt0 i l).elim)
  rw [root,root] at t
  exact ⟨n,h,t⟩

theorem no_stop (p : Region M P) (q : Local L P)
    (e : ∀ a, At mode U P b L a L) :
    ∃ n, L ≤ n ∧ Ratio mode b (size (leftIn U n) n) (size P n) :=
  stopping p q (F:=fun _ _ => False) (fun _ _ => D.no _) (fun _ _ _ _ r => r)
    (fun _ _ h => h.elim) (fun a _ => e a)

end Reading
end RR.Internal
