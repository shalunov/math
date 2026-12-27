import IU863Positive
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

namespace Search
variable {o a b : Fn M} {P Q : N M → Prop}
variable {R : (N M → Prop) → N M → Prop}

theorem foundTest (h : Computes o a) (u : Computes o b) :
    Test o (fun i => Found (a i) (b i)) :=
  (Test.lt u h.left).and (Test.eq (h.look u) (.kon _))

def addFact (R : (N M → Prop) → N M → Prop) (n w : N M) :=
  tab (S n) (fun j => sign M (Found w j ∨ j = lo (lo n) ∧ R (Found w) (lo n)))
def agenda (R : (N M → Prop) → N M → Prop) := iter 0 (addFact R)

namespace Pos
theorem update (h : Pos o R) (d : Computes o a) (e : Computes o b) :
    Computes o (fun i => addFact R (a i) (b i)) := by
  have f := d.ap Computes.ident.left
  have u := e.ap Computes.ident.left
  apply Computes.tab (r:=fun i j =>
    sign M (Found (b i) j ∨ j = lo (lo (a i)) ∧ R (Found (b i)) (lo (a i)))) d.succ
  exact (foundTest u Computes.ident.right).or
    ((Test.eq Computes.ident.right f.left.left).and (h.run u f.left))

theorem stepD (h : Pos o R) : Step (addFact R) := by
  intro Γ A i j u v
  simpa only [lo_cp,hi_cp] using
    (FnV.fixed (h.update Computes.ident.left Computes.ident.right).1).call (u.cp v)

theorem computable (h : Pos o R) : Computes o (agenda R) :=
  Computes.loop (s:=fun _ => addFact R) Computes.ident (.kon _)
    (h.update Computes.ident.right.left Computes.ident.right.right)

theorem found_next (h : Pos o R) (n j : N M) :
    Found (agenda R (S n)) j ↔
    Found (agenda R n) j ∨ j = lo (lo n) ∧ R (Found (agenda R n)) (lo n) := by
  let w := agenda R n
  have y : Inside (fun i => sign M (Found w i ∨ i = lo (lo n) ∧ R (Found w) (lo n))) :=
    (show Computes o _ from (foundTest (.kon w) Computes.ident).or
      ((Test.eq Computes.ident (.kon _)).and (h.run (.kon _) (.kon _)))).1
  have l : lo (agenda R n) = n := by
    rcases casesN n with rfl|⟨b,rfl⟩
    · rw [agenda,iter_zero _ h.stepD,lo_zero]
    rw [agenda,iter_succ _ h.stepD,addFact,lo_tab]
  rw [agenda,iter_succ _ h.stepD,Found,addFact,lo_tab]
  constructor
  · rintro ⟨p,v⟩
    erw [look_tab y p,sign_iff] at v
    exact v
  intro v
  have d : j < S n := by
    rcases v with v|⟨rfl,_⟩
    · exact trans (l ▸ v.1 : j < n) (next _)
    apply ltS.mpr
    have left (x : N M) : lo x ≤ x := by
      simpa only [Masking.coords] using cpL (lo x) (hi x)
    exact ll (left _) (left _)
  exact ⟨d,by erw [look_tab y d,sign_iff]; exact v⟩

theorem growing (h : Pos o R) : Growing (agenda R) := by
  intro n m l x p
  apply D.ind (r:=fun j => n ≤ j → Found (agenda R j) x) _ _ _ m l
  · apply D.imp; · fg
    exact (foundTest h.computable (.kon x)).form (Num.norm (V.root _))
  · intro u; exact (anti u (zle _)) ▸ p
  intro j ih e
  rcases e with rfl|d
  · exact p
  exact (h.found_next _ _).mpr (.inl (ih (ltS.mp d)))

def Provable (R : (N M → Prop) → N M → Prop) := Union (agenda R)
theorem insert (h : Pos o R) {z : N M} (v : R (Provable R) z) : Provable R (lo z) := by
  obtain ⟨n,d⟩ := h.approx _ h.computable.1 h.growing z v
  refine ⟨S (cp z n),(h.found_next _ _).mpr (.inr ?_)⟩
  rw [lo_cp]
  exact ⟨rfl,h.mono _ _ (h.growing _ _ (cpR _ _)) z d⟩

theorem endForm (h : Pos o R) (d : Num A i) : D A (fun t => Provable R (i t)) := by
  apply D.exN
  let a := (FnV.fixed h.computable.1).call (Num.norm (V.last A))
  exact (d.up.lt a.lo).and ((a.look d.up).eq (Num.const _))

theorem elim (h : Pos o R) (p : LocalPred M P)
    (e : ∀ i, R P i → P (lo i)) (z : N M) (v : Provable R z) : P z := by
  obtain ⟨n,d⟩ := v
  suffices ∀ x, Found (agenda R n) x → P x from this _ d
  apply D.ind (r:=fun n => ∀ x, Found (agenda R n) x → P x) _ _ _ n
  · apply D.allN; apply D.imp _ (p (Num.norm (V.last _)))
    let q := (FnV.fixed h.computable.1).call (Num.norm (V.root M)).up
    let j := Num.norm (V.last (IU823FO.base M))
    exact (j.lt q.lo).and ((q.look j).eq (Num.const _))
  · intro x g
    rw [agenda,iter_zero _ h.stepD,Found,lo_zero] at g
    exact (lt0 _ g.1).elim
  intro n ih x g
  rcases (h.found_next _ _).mp g with f|⟨rfl,q⟩
  · exact ih x f
  exact e _ (h.mono _ _ ih _ q)

end Pos
end Search

end IU863.Labels
end
