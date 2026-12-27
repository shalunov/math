import Enumerated224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

open IU221FO IU823FO.Machine
variable {B : Real M} {k i j L : N M} {x : Real M}

def entryTime (B : Real M) (k : N M) (x : Real M) (n : N M) :=
  Smallest (fun t => stage B k t x) n

def chosen (B : Real M) (k i : N M) :=
  Level (lo i) i ∧ entryTime B k (unword i) (lo i)

theorem chosenD (B : Real M) (k : N M) : LocalPred M (chosen B k) := by
  intro Γ A i a
  let p := unwordD a
  refine (levelD a.lo a).and ((stageD (RV.const _) (Num.const _) a.lo p).and ?_)
  apply D.allN
  let u := Num.norm (V.last A)
  exact (u.lt a.lo.up).imp (stageD (RV.const _) (Num.const _) u p.up).neg

theorem entered {n : N M} {y : Real M} (h : entryTime B k x n) (p : Agree x y n) :
    entryTime B k y n :=
  ⟨stageL _ _ _ _ _ p h.1,fun t l u =>
    h.2 _ l (stageL _ _ t _ _ (fun i a => (p i (trans a l)).symm) u)⟩

theorem pickWord (h : OpenAt B k x) :
    ∃ i, chosen B k i ∧ Agree x (unword i) (lo i) := by
  obtain ⟨n,e⟩ := least (P:=fun n => stage B k n x)
    (stageD (RV.const _) (Num.const _) (Num.norm (V.root _)) (RV.const _))
    ((covered _ _ _).mp h)
  have a := agreeCyl (unword_cyl (Cyl x n))
  refine ⟨Cyl x n,?_⟩
  unfold chosen
  rw [show lo (Cyl x n) = n from lo_tab _ _]
  exact ⟨⟨⟨x,rfl⟩,entered e a⟩,a⟩

theorem asEntry (h : chosen B k i) (a : Agree x (unword i) (lo i)) :
    entryTime B k x (lo i) :=
  entered h.2 (fun t u => (a t u).symm)

theorem wordUnique (h : chosen B k i) (g : chosen B k j)
    (a : Agree x (unword i) (lo i)) (b : Agree x (unword j) (lo j)) : i = j := by
  have e := Smallest.eq (asEntry h a) (asEntry g b)
  exact (lev_round h.1).trans ((cyl_eq a).symm.trans
    ((congrArg (Cyl x) e).trans ((cyl_eq b).trans (lev_round g.1).symm)))

def used (B : Real M) (k m : N M) (x : Real M) :=
  ∃ i, i < m ∧ chosen B k i ∧ Agree x (unword i) (lo i)

theorem usedD (B : Real M) (k : N M) : ChoiceDef M (used B k) := by
  intro Γ A i x a r
  apply D.exN
  let w := Num.norm (V.last A)
  exact (w.lt a.up).and ((chosenD B k w).and (agreeD r.up (unwordD w) w.lo))

theorem usedR (B : Real M) (k m : N M) : Region M (used B k m) :=
  fun x => usedD B k (Num.const _) x

def lens (B : Real M) (k i : N M) :=
  if chosen B (S k) i then lo i else IU863.lengths (S k) i

theorem lensIn (B : Real M) (k : N M) : Inside (lens B k) := by
  let i := Num.norm (V.root M)
  exact graph_exists (Num.cond (chosenD B (S k) i) i.lo ((Num.const (S k)).add i.s))

theorem usedBound (h : Bound B (S k)) {m : N M}
    (t : ∀ i, i < m → lens B k i ≤ L) :
    stretch (size (used B (S k) m) L) (S k) ≤ pow L := by
  apply ll _ ((bound_iff _ _).mp h L)
  apply stretch_mono
  apply (size_card (usedR _ _ _) L).subset (hit_count _ _ _)
  rintro w ⟨x,rfl,i,hi,u,a⟩
  have e := t i hi
  rw [lens,ite_eq_left u] at e
  exact ⟨x,rfl,stage_mono e x (asEntry u a).1⟩

theorem usedSucc (h : chosen B (S k) i) (t : ∀ j, j < S i → lens B k j ≤ L) :
    size (used B (S k) (S i)) L =
      plus (size (used B (S k) i) L) (size (fun x => Agree x (unword i) (lo i)) L) := by
  apply size_add (usedR _ _ _) (fun x => agreeD x (RV.const _) (Num.const _))
  · rintro x y v ⟨j,r,u,a⟩
    have e := t j (trans r (next _))
    rw [lens,ite_eq_left u] at e
    exact ⟨j,r,u,fun z l => (v _ (tll l e)).symm.trans (a z l)⟩
  · rintro x ⟨j,l,u,a⟩ b
    exact ne_of_lt l (wordUnique u h a b)
  intro x
  constructor
  · rintro ⟨j,l,u,a⟩
    rcases ltS.mp l with rfl|v
    · exact .inr a
    exact .inl ⟨j,v,u,a⟩
  rintro (⟨j,l,u,a⟩|b)
  · exact ⟨j,trans l (next _),u,a⟩
  exact ⟨i,next _,h,b⟩

end Joined224
