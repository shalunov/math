import RecodeResponse824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed IU824Pick
noncomputable section
namespace Brief824.Degree.ConeMachine
universe u
variable {M : Model.{u}} (h : ZF M.toSets)
variable {Γ : Type u} {A : Ctx M Γ} {a : Γ → Real M} {i : Γ → N M} {s : Γ → M.obj}
variable {H K W E T r f : M.obj} {side : Bool}

variable {x y b : Real M} {n m : N M}

theorem placed_step (p : placed H T side b x n) :
    ∃ y : Real M, placed H T side b y (S n) := by
  let P := fun i => (i < n ∧ bit x i = 1) ∨ (i = n ∧ saysOne H T side b x n)
  let i := Num.norm (V.root M)
  let k := Num.const (A:=base M) n
  have d : D (base M) (fun z => P (asN M z)) := ((i.lt k).and
    ((bitD (RV.const x) i).eq (Num.const 1))).or
    ((i.eq k).and (saysOneD H T side b (RV.const x) k))
  obtain ⟨y,w⟩ := realBy P d
  have e : Agree x y n := by
    intro j l
    apply bitEq
    rw [w]
    simp only [P,l,ne_of_lt l,true_and,false_and,or_false]
  refine ⟨y,?_⟩
  intro j l
  rcases ltS.mp l with rfl|g
  · rw [← saysOne_agree H T side b e,w]
    simp only [P,ir,false_and,true_and,false_or]
  exact placed_agree p (IU823FO.refl _) e _ g

theorem finite_placement (H T : M.obj) (side : Bool) (b : Real M) (n : N M) :
    ∃ x : Real M, placed H T side b x n := by
  refine D.ind (r:=fun i => ∃ x, placed H T side b x i) ?_ ?_ ?_ n
  · apply D.exR
    exact placedD H T side b (RV.view (V.last (base M))) (Num.norm (V.root M)).up
  · exact ⟨b,fun i v => False.elim (lt0 i v)⟩
  rintro i ⟨x,p⟩
  exact placed_step p

theorem full_placement (H T : M.obj) (side : Bool) (b : Real M) :
    ∃ x : Real M, ∀ n, bit x n = 1 ↔ saysOne H T side b x n := by
  let P := fun i => ∃ x, placed H T side b x (S i) ∧ bit x i = 1
  have d : D (base M) (fun z => P (asN M z)) := by
    apply D.exR
    let x := RV.view (V.last (base M))
    let i := (Num.norm (V.root M)).up
    exact (placedD H T side b x i.s).and ((bitD x i).eq (Num.const 1))
  obtain ⟨x,c⟩ := realBy P d
  refine ⟨x,?_⟩
  intro n
  obtain ⟨y,p⟩ := finite_placement H T side b (S n)
  have e : Agree x y (S n) := by
    intro i v
    apply bitEq
    rw [c]
    constructor
    · rintro ⟨z,q,j⟩
      exact (placed_unique q p (Sle.mpr v) _ (IU823FO.next _)).symm.trans j
    · exact fun t => ⟨y,fun _ l => p _ (tll l (Sle.mpr v)),t⟩
  exact placed_agree p (IU823FO.refl _) (fun i v => (e i v).symm) n (IU823FO.next _)

end Brief824.Degree.ConeMachine
