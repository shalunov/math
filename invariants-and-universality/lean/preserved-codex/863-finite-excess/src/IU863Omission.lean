import IU863Shift
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Masking
open Prefix
variable {G : M.obj} {C E U a b c r s : Real M} {n k h T m q : N M}

/-- Failure of the two-record query on the right half alone. -/
def Omission (G : M.obj) (E U : Real M) (n k : N M) (a : Real M) :=
  Domain U k a ∧ Domain U k (mask a) ∧
    ∃ r s i j, Tagged E G n a r i ∧ Tagged E G n (mask a) s j ∧
      degree r = degree s ∧ ¬ TLe (right a) (join r s)

theorem taggedD (G : M.obj) (E : Real M) (n : N M)
    (v : RV A x) (w : RV A y) (p : Num A i) :
    D A (fun t => Tagged E G n (x t) (y t) (i t)) := by
  apply D.and (allOpenD (RV.const _) v).neg
  apply D.and (p.lt (Num.const _))
  apply D.exR
  let u := RV.view (V.last A)
  exact (relD (V.const _) v.up u).and
    (((colD u p.up).v.eq w.up.v).congr (fun _ => ⟨Real.ext,congrArg Real.v⟩))

theorem omissionD (G : M.obj) (E U : Real M) (n k : N M) :
    Region M (Omission G E U n k) := by
  intro Γ A x v
  apply D.and (domainD _ _ v)
  apply D.and (domainD _ _ (maskD v))
  apply D.exR; apply D.exR; apply D.exN; apply D.exN
  let a := v.up.up.up.up
  let r := (RV.view (V.last A)).up.up.up
  let s := (RV.view (V.last A.up)).up.up
  exact (taggedD _ _ _ a r (Num.norm (V.last _)).up).and
    ((taggedD _ _ _ (maskD a) s (Num.norm (V.last _))).and
      (((V.degree r).eq (V.degree s)).and (D.TLe (rightD a) (r.join s)).neg))

theorem matching (d : Borel G C) (f : Match E G n) {i : N M}
    (v : Tagged E G n a r i) (u : Good E b) (e : degree a = degree b) :
    ∃ s j, Tagged E G n b s j ∧ degree r = degree s := by
  obtain ⟨l,t,y,p,rfl⟩ := v
  obtain ⟨j,z,h,_⟩ := f _ _ _ _ l u p (out_rel d b) e i t
  exact ⟨_,j,tagged d u z,h⟩

theorem right_of_success (d : Borel G C) (f : Match E G n)
    (g : ∀ x, Domain U k x → Good E x)
    (l : Domain U k a) (t : Domain U k (mask a))
    (w : ¬Omission G E U n k a) {i : N M}
    (v : Tagged E G n a r i) : TLe (right a) r := by
  obtain ⟨s,j,u,e⟩ := matching d f v (g _ t) (mask_degree a)
  have q : TLe (right a) (join r s) :=
    Classical.byContradiction (fun b => w ⟨l,t,r,s,i,j,v,u,e,b⟩)
  exact q.trans (join_le (TLe.refl _) ((degree_eq _ _).mp e).2)

/-- The two individual half computations concern the very same degree.
Permuting the finite list is harmless. -/
theorem both_halves (d : Borel G C) (f : Match E G n)
    (g : ∀ x, Domain U k x → Good E x)
    (x : Four U k a) (w : ¬ Omission G E U n k a) (y : ¬ Omission G E U n k (swap a))
    {i : N M} (v : Tagged E G n a r i) : TLe a r := by
  obtain ⟨p,t,l,m⟩ := x
  have b := right_of_success d f g p t w v
  obtain ⟨s,j,u,e⟩ := matching d f v (g _ l) (swap_degree a)
  have z := (right_of_success d f g l m y u).trans ((degree_eq _ _).mp e).2
  rw [swap,right_join] at z
  have q := join_le z b
  rwa [split_join] at q

theorem loosen {P : Real M → Prop} {l : N M} (u : Thin P k) (r : l ≤ k) : Thin P l := by
  obtain ⟨B,e,b⟩ := u
  let t := Num.norm (V.root M)
  obtain ⟨U,v⟩ := mark_set (fun _ w => Mark B k w)
    (markD (RV.const _) (Num.const _) t.hi)
  refine ⟨U,(bound_iff _ _).mpr (fun m => ?_),fun a g => ?_⟩
  · have y : Hit U l m = Hit B k m := by funext w; simp only [Hit,v]
    rw [charge,y]
    apply ll _ ((bound_iff _ _).mp e m)
    obtain ⟨x,z⟩ := apart r
    let c := charge B k m
    have h (j) : stretch c l ≤ stretch c (plus l j) := by
      apply D.ind (r:=fun j => stretch c l ≤ stretch c (plus l j)) _ _ _ j
      · exact (Num.const _).le (stretchD (Num.const _) ((Num.const _).add (Num.norm (V.root M))))
      · rw [p0]; exact refl _
      intro j q; rw [ps,stretch_s]; exact ll q (leP _ _)
    change stretch c l ≤ stretch c k
    exact (show stretch c (plus l x) = stretch c k from congrArg (stretch c) z.symm) ▸ h x
  obtain ⟨w,j,p⟩ := b a g
  exact ⟨w,(v _ _).mpr j,p⟩

/-- Even a single omission set of cost at most 1/8 would contradict
pointwise omission once the table exception has cost at most 1/16. -/
theorem omissions_large (v : Undecoded M n G C E) (u : Bound U (S (S (S (S k)))))
    (g : ∀ a, Domain U (S (S (S (S k)))) a → Good E a) :
    ¬Thin (Omission G E U n (S (S (S (S k))))) (S (S (S 0))) := by
  obtain ⟨l,d,_,_,_,_,f,_,_,w⟩ := v
  intro t
  obtain ⟨V,b,h⟩ := (loosen (four_cost u) (monoS (monoS (zle k)))).either (t.either (thin_pull (swap_perm M) t))
  obtain ⟨a,r⟩ := avoids V b
  have p := fun q => r (h a q)
  have x := not_not.mp (fun y => p (.inl y))
  have z := tagged d (g _ x.1) l
  exact w a _ _ z (both_halves d f g x (fun y => p (.inr (.inl y)))
    (fun y => p (.inr (.inr y))) z)

def Node (G : M.obj) (C E : Real M) (n : N M)
    (a r : Real M) (t : N M) :=
  ∃ i, Tagged E G n a r i ∧ Chart.tag G C E a r i = t

theorem Node.leading (d : Borel G C) (f : CountableFibers E G n)
    {t : N M} (p : Node G C E n a r t) : lo t = bit a 0 := by
  obtain ⟨_,w,rfl⟩ := p
  exact (numbered_inverse d f _ _ _ w).2.1

theorem Node.child (d : Borel G C)
    (z : Correct G C E U n h k T m move) (g : ∀ a, Domain U k a → Good E a)
    {t j : N M} (p : Node G C E n a r t) (l : j < h)
    (u : Domain U k a) (v : Domain U k (move j a)) :
    ∃ s, Node G C E n (move j a) s (lo (step T m j t r)) ∧
      degree r = degree s ∧ ReadsProgram r s (hi (step T m j t r)) := by
  obtain ⟨i,w,rfl⟩ := p
  obtain ⟨o,y,e,b,f⟩ := z a r i u w j l (g _ v) (move_degree j a)
  exact ⟨_,⟨o,tagged d (g _ v) y,b.symm⟩,e,f⟩

/-- On any two genuine records the current answer is already in
the two tag heads. Every common successor advances the payload. -/
theorem first_answer (d : Borel G C) (f : CountableFibers E G n)
    {t u : N M} (p : Node G C E n a r t) (v : Node G C E n b s u)
    (e : Plan a b c q) : bx (lo t) (lo u) = bit c q := by
  rw [p.leading d f,v.leading d f]; exact e.bit
end Masking

end IU863.Labels
end
