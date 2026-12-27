import I8111Tower

/-! Definable inverse families. Finite downward solutions are assembled inside the model. Uniqueness below any common coordinate is internal induction. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Tower
universe u
variable {M : Model.{u}}
open Classical Internal
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T T₀ T₁ : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}

variable {R S₀ S₁ : Γ → Tree M} {ι : Γ → N M}
variable {E Z : M.obj}

variable {Φ : N M → M.obj → Prop} {π : N M → M.obj → M.obj}


def Test (M : Model.{u}) (Φ : N M → M.obj → Prop) :=
  ∀ {Γ : Type u} {C : Ctx M Γ} {i : Γ → N M} {u : Γ → M.obj},
    Num C i → V C u → D C (fun j => Φ (i j) (u j))
def Operation (M : Model.{u}) (π : N M → M.obj → M.obj) :=
  ∀ {Γ : Type u} {C : Ctx M Γ} {i : Γ → N M} {u : Γ → M.obj},
    Num C i → V C u → V C (fun j => π (i j) (u j))
def Along (Φ : N M → M.obj → Prop) (π : N M → M.obj → M.obj) (b : M.obj) (i : N M) :=
  Φ i (atRow b i) ∧ π i (atRow b (S i)) = atRow b i
def Thread (Φ : N M → M.obj → Prop) (π : N M → M.obj → M.obj) (b : M.obj) :=
  ExactSeq M b ∧ ∀ i, Along Φ π b i
def Partial (Φ : N M → M.obj → Prop) (π : N M → M.obj → M.obj) (b : M.obj) (i : N M) :=
  ∀ j : N M, j < i → Along Φ π b j

structure Diagram (Φ : N M → M.obj → Prop) (π : N M → M.obj → M.obj) (l : N M) : Prop where
  test : Test M Φ
  op : Operation M π
  maps : ∀ i y, Φ (S i) y → Φ i (π i y)
  unique : ∀ i, l ≤ i → ∀ x, Φ i x → ∃ y, Φ (S i) y ∧ π i y = x ∧
    ∀ z, Φ (S i) z → π i z = x → z = y

theorem alongD (a : Test M Φ) (b : Operation M π) (x : V C u) (n : Num C i) :
    D C (fun j => Along Φ π (u j) (i j)) :=
  (a n (x.rd n.v)).and ((b n (x.rd n.s.v)).eq (x.rd n.v))

theorem threadD (a : Test M Φ) (b : Operation M π) (x : V C u) :
    D C (fun i => Thread Φ π (u i)) := by
  apply D.and
  · unfold ExactSeq; fo
  apply D.allN
  exact alongD a b x.up (Num.norm (V.last _))

theorem partialD (a : Test M Φ) (b : Operation M π) (x : V C u) (n : Num C i) :
    D C (fun j => Partial Φ π (u j) (i j)) := by
  apply D.allN
  let t := Num.norm (V.last C)
  exact (t.lt n.up).imp (alongD a b x.up t)

theorem Diagram.below (a : Diagram Φ π l) (m : Φ n x) : ∃ b, Partial Φ π b n ∧ atRow b n = x := by
  suffices ∀ i y, Φ i y → ∃ b, Partial Φ π b i ∧ atRow b i = y from this n x m
  intro i
  apply D.ind (r:=fun j => ∀ y, Φ j y → ∃ b, Partial Φ π b j ∧ atRow b j = y) _ _ _ i
  · let t := Num.norm (V.root M)
    let y := V.last (base M)
    let b := V.last (base M).up
    apply D.all
    apply D.imp (a.test t.up y)
    apply D.ex
    exact (partialD a.test a.op b t.up.up).and ((b.rd t.up.up.v).eq y.up)
  · intro y _
    exact ⟨snoc M.empty 0 y,fun j d => (lt0 _ d).elim,snoc_last _ _ _⟩
  intro j ih y z
  obtain ⟨g,h,t⟩ := ih _ (a.maps _ _ z)
  refine ⟨snoc g (S j) y,?_,snoc_last _ _ _⟩
  intro r u
  unfold Along
  unfold atRow
  rw [snoc_old _ _ u]
  rcases ltS.mp u with rfl|w
  · rw [snoc_last]
    exact ⟨by rw [show read M g _ = _ from t]; exact a.maps _ _ z,t.symm⟩
  rw [snoc_old _ _ (Sle.mp (monoS (Sle.mpr w)))]
  exact h _ w

theorem Thread.down (a : Thread Φ π b) (d : Thread Φ π g) (e : atRow b n = atRow g n)
    (h : m ≤ n) : atRow b m = atRow g m := by
  suffices ∀ i, atRow b i = atRow g i → ∀ j, j ≤ i → atRow b j = atRow g j from this _ e _ h
  intro i
  apply D.ind (r:=fun i => atRow b i = atRow g i → ∀ j, j ≤ i → atRow b j = atRow g j) _ _ _ i
  · let t := Num.norm (V.root M)
    let y := Num.norm (V.last (base M))
    apply D.imp (((V.const b).rd t.v).eq ((V.const g).rd t.v))
    apply D.allN
    exact (y.le t.up).imp (((V.const b).rd y.v).eq ((V.const g).rd y.v))
  · intro u j r
    rwa [anti r (zle _)]
  intro i ih t j r
  rcases r with rfl|r
  · exact t
  exact ih (by rw [← (a.2 i).2,← (d.2 i).2,t]) _ (ltS.mp r)

end IU8111DC.TreeGame.Challenge.Tower
