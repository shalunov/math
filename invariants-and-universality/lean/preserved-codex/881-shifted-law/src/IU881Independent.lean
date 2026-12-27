import IU881MarginalTests
/-! Remove every other row (and the leading variable) from the two
tests. The pair test uses two distinct, fixed fair rows. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v : M.obj} {k n m l : N M}
variable {I J a b σ F c d j₀ i₀ j₁ : M.obj}


def wiring (M : Model.{u}) (p : N M → N M → Prop) :=
  cut M (cross M M.omega M.omega) fun t =>
    ∃ i j : N M, t = M.ordered i.v j.v ∧ p i j

theorem wiring_edge {p : N M → N M → Prop}
    (d : D (base M).up.up fun a => p (asN M a.1.2) (asN M a.2)) (i j : N M) :
    edge (wiring M p) i j ↔ p i j := by
  have v : D (base M) (fun t => ∃ i j : N M, t = M.ordered i.v j.v ∧ p i j) := by
    apply D.exN; apply D.exN; apply D.and; · fo
    exact d
  unfold edge wiring
  rw [mem_cut _ v,and_iff_right (in_cross i.ok j.ok)]
  constructor
  · rintro ⟨k,l,e,h⟩
    obtain ⟨a,b⟩ := op_inj (M:=M) e
    rwa [N.ext a,N.ext b]
  · exact fun h => ⟨i,j,rfl,h⟩

theorem row_test (i : N M) {p : Real M → Prop}
    (h : Fair M fun z => p (row M z i)) : Fair M p := by
  let r := fun k l => k = cp i l
  have d : D (base M).up.up (fun a => r (asN M a.1.2) (asN M a.2)) := by unfold r; fd
  have u : partialBij M (wiring M r) := by
    unfold partialBij; simp only [wiring_edge d,r]
    exact ⟨fun _ _ _ a b => (cp_inj (a.symm.trans b)).2,fun _ _ _ a b => a.trans b.symm⟩
  apply transport u _ h
  intro x y e
  have v : row M x i = y := by
    apply Real.by_mem; intro j
    rw [row_spec]
    exact e _ _ ((wiring_edge d _ _).mpr rfl)
  rw [v]; exact id

theorem pair_test (i j : N M) (ne : i ≠ j) {p : Real M → Real M → Prop}
    (h : Fair M fun z => p (row M z i) (row M z j)) :
    Fair M fun z => p (row M z 0) (row M z 1) := by
  let r := fun k l => (∃ t, k = cp i t ∧ l = cp 0 t) ∨ (∃ t, k = cp j t ∧ l = cp 1 t)
  have d : D (base M).up.up (fun a => r (asN M a.1.2) (asN M a.2)) := by unfold r; fd
  have u : partialBij M (wiring M r) := by
    unfold partialBij; simp only [wiring_edge d,r]
    constructor
    · rintro _ _ _ (⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩) (⟨v,a,rfl⟩|⟨v,a,rfl⟩)
      · rw [(cp_inj a).2]
      · exact (ne (cp_inj a).1).elim
      · exact (ne (cp_inj a).1.symm).elim
      · rw [(cp_inj a).2]
    · rintro _ _ _ (⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩) (⟨v,rfl,a⟩|⟨v,rfl,a⟩)
      · rw [(cp_inj a).2]
      · exact (nz (cp_inj a).1.symm).elim
      · exact (nz (cp_inj a).1).elim
      · rw [(cp_inj a).2]
  apply transport u _ h
  intro x y e
  have a : row M x i = row M y 0 := by
    apply Real.by_mem; intro t
    rw [row_spec,row_spec]
    exact e _ _ ((wiring_edge d _ _).mpr (.inl ⟨_,rfl,rfl⟩))
  have b : row M x j = row M y 1 := by
    apply Real.by_mem; intro t
    rw [row_spec,row_spec]
    exact e _ _ ((wiring_edge d _ _).mpr (.inr ⟨_,rfl,rfl⟩))
  rw [a,b]; exact id

def newConstant (M : Model.{u}) :=
  ∃ c p : Real M, ¬ TLe c p ∧ Fair M (fun z => TLe c (join p z))

def commonLower (M : Model.{u}) :=
  ∃ p q : Real M, ∀ r : Real M, Fair M fun z => extra M (degree r)
    (degree (join p (row M z 0))) (degree (join q (row M z 1)))

theorem parameter_or_constant (hf : Maps M (source M I) (source M J) F)
    (law : realizes M I a J b F) (h : captures M I a F j₀ i₀) (hj : M.mem j₀ J) :
    TLe (parameter M a i₀) (parameter M b j₀) ∨ newConstant M := by
  by_cases t : TLe (parameter M a i₀) (parameter M b j₀)
  · exact .inl t
  exact .inr ⟨_,_,t,row_test (p:=fun z => TLe (parameter M a i₀) (join (parameter M b j₀) z))
    _ (parameter_test hf law h hj)⟩

theorem duplicate_row (jb : lists M J b) (hf : Maps M (source M I) (source M J) F)
    (law : realizes M I a J b F)
    (u : captures M I a F j₀ i₀) (v : captures M I a F j₁ i₀)
    (hj : M.mem j₀ J) (hk : M.mem j₁ J) (ne : j₀ ≠ j₁) : commonLower M := by
  have n : asN M j₀ ≠ asN M j₁ := by
    intro e
    have q := congrArg N.v e
    rw [norm_index jb hj,norm_index jb hk] at q
    exact ne q
  refine ⟨parameter M b j₀,parameter M b j₁,fun r => ?_⟩
  exact pair_test (p:=fun x y => extra M (degree r) (degree (join (parameter M b j₀) x))
    (degree (join (parameter M b j₁) y))) _ _ n (shared_test hf law u v hj hk r)

end IU881.Shift
