import RR.ModelDomain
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

/-- Count at an absolute level n inside a prefix of length m. -/
def onBlock (P : Real M → Prop) (a : Real M) (m : N M) (x : Real M) :=
  Agree a x m ∧ P x
def amt (P : Real M → Prop) (a : Real M) (m n : N M) := size (onBlock P a m) n
def leftIn (U : Real M) (n : N M) (x : Real M) := ¬stage U 0 n x

theorem blockR (p : Region M P) (a : Real M) (m : N M) : Region M (onBlock P a m) :=
  fun x => (agreeD (RV.const _) x (Num.const _)).and (p x)
theorem blockL (p : Local n P) (a : Real M) (l : m ≤ n) : Local n (onBlock P a m) :=
  fun r s z h => ⟨fun i g => (h.1 i g).trans (z i (tll g l)),p r s z h.2⟩
theorem leftR (U : Real M) (n : N M) : Region M (leftIn U n) :=
  fun x => (stageR _ _ _ x).neg
theorem leftL (U : Real M) (n : N M) : Local n (leftIn U n) := (stageL _ _ _).neg

theorem amtD {u v : Γ → N M} {z : Γ → Real M} (p : Region M P)
    (a : RV A z) (m : Num A u) (n : Num A v) :
    Num A (fun q => amt P (z q) (u q) (v q)) := by
  apply countD (P:=fun q => slice (onBlock P (z q) (u q)) (v q))
  apply D.exR
  let w := (Num.norm (V.last A)).up
  let x := RV.view (V.last A.up)
  exact (w.eq (cylD x n.up.up)).and ((agreeD a.up.up x m.up.up).and (p x))

theorem leftD {u v : Γ → N M} {z : Γ → Real M} (U : Real M)
    (a : RV A z) (m : Num A u) (n : Num A v) :
    Num A (fun q => amt (leftIn U (v q)) (z q) (u q) (v q)) := by
  apply countD (P:=fun q => slice (onBlock (leftIn U (v q)) (z q) (u q)) (v q))
  apply D.exR
  let w := (Num.norm (V.last A)).up
  let x := RV.view (V.last A.up)
  exact (w.eq (cylD x n.up.up)).and ((agreeD a.up.up x m.up.up).and
    (stageD (RV.const _) (Num.const _) n.up.up x).neg)

theorem amt_eq (h : ∀ x, Agree a x m → (P x ↔ Q x)) :
    amt P a m n = amt Q a m n := by
  have e : onBlock P a m = onBlock Q a m := by
    funext x;apply propext
    exact ⟨fun t => ⟨t.1,(h x t.1).mp t.2⟩, fun t => ⟨t.1,(h x t.1).mpr t.2⟩⟩
  rw [amt,amt,e]

theorem root (P : Real M → Prop) (a : Real M) (n : N M) : amt P a 0 n = size P n := by
  have e : onBlock P a 0 = P := by
    funext x; apply propext
    exact ⟨And.right,fun t => ⟨fun i l => (lt0 i l).elim,t⟩⟩
  rw [amt,e]

theorem zero (h : ∀ x, Agree a x m → ¬P x) : amt P a m n = 0 := by
  apply Card.value;apply Card.zero
  rintro _ ⟨x,_,d,g⟩
  exact h x d g

theorem split (l : S m ≤ n) (u : Agree a r m) (v : Agree a r' m)
    (z : bit r m = 0) (o : bit r' m = 1) (p : Region M P) (q : Local n P) :
    amt P a m n = plus (amt P r (S m) n) (amt P r' (S m) n) := by
  apply size_add (blockR p _ _) (blockR p _ _) (blockL q _ l)
  · exact fun _ h g => nz (o.symm.trans ((g.1 _ (next _)).trans
      ((h.1 _ (next _)).symm.trans z)))
  intro x
  constructor
  · rintro ⟨ag,t⟩
    have d : bit x m = 0 ∨ bit x m = 1 := by unfold bit; split <;> simp
    rcases d with d|d
    · exact .inl ⟨fun i hi => (ltS.mp hi).elim (by rintro rfl; exact z.trans d.symm)
        (fun g => (u i g).symm.trans (ag i g)),t⟩
    exact .inr ⟨fun i hi => (ltS.mp hi).elim (by rintro rfl; exact o.trans d.symm)
      (fun g => (v i g).symm.trans (ag i g)),t⟩
  rintro (⟨h,d⟩|⟨h,d⟩)
  · exact ⟨fun i g => (u i g).trans (h i (IU823FO.trans g (next _))),d⟩
  exact ⟨fun i g => (v i g).trans (h i (IU823FO.trans g (next _))),d⟩

end Reading
end RR.Internal
