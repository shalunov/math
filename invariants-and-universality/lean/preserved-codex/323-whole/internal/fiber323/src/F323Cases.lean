import F323Canon
open IU16410 IU823FO Classical CE321
noncomputable section
namespace Fiber323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k : Γ → M.obj} {a b c x y z n w v e S U i t R B d₀ : M.obj}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000


variable {m : N M} {L : M.obj} {K : M.obj → M.obj}

theorem finiteCase (c : Classifier M m e L K) (p : On M m.v e L y w)
    (r : ∀ v, On M m.v e L y v → Rigid M m.v v (K v)) :
    Small M (tuples M m.v e L y) := by
  let H := fun R v => Sound M (K w) (K v) R ∧ Hits M m.v m.v w v R
  have dh : ∀ {Δ : Type u} {B : Ctx M Δ} {l r : Δ → M.obj}, V B l → V B r →
      D B (fun x => H (l x) (r x)) := by
    intro Δ B l r dl dr
    have dk := c.definable dr
    unfold H Sound Hits; so
    all_goals first | exact dl.up.up.up.up | exact dk.up.up.up.up | exact dl.up | exact dr.up
  apply cover dh ((nsmall m).power.product (nsmall m).power).power
  · intro v hv
    have q := tupleAt.mp hv
    obtain ⟨R,t,k,h⟩ := c.compare w v p.1.1 q.1.1 (p.2.trans q.2.symm)
    refine ⟨R,(M.power_spec _ _).mpr ?_,k,h⟩
    intro z hz
    obtain ⟨i,j,hi,hj,rfl⟩ := (mem_prod _ _ _).mp (t.typed _ hz)
    exact (mem_prod _ _ _).mpr ⟨_,_,(actual m w).bounds _ hi,(actual m v).bounds _ hj,rfl⟩
  intro R _
  have d : D (base M) (H R) := dh (V.const R) (V.root M)
  by_cases u : ∃ v, M.mem v (tuples M m.v e L y) ∧ H R v
  · obtain ⟨v,hv,k,h⟩ := u
    have q := tupleAt.mp hv
    apply (fitRigid c q k h (r v q)).down
    intro x hx; rw [mem_cut _ d] at hx
    rw [mem_cut _ (by unfold Hits; so)]
    exact ⟨hx.1,hx.2.2⟩
  apply emptySmall; intro v hv
  exact u ⟨v,(mem_cut _ d _).mp hv⟩

theorem smallLevel (o : Bool) (s : Small M (tuples M n e L y)) :
    IU323.Alternatives M (level M o n e L y) := by
  have t := fin (s.image (dr o (V.const n) (V.root M)))
  exact ⟨.inl t,fun h => h.2 t⟩

theorem casesOn (c : Classifier M m e L K) (o : Bool) (y : M.obj) :
    IU323.Alternatives M (level M o m.v e L y) := by
  have l := atLevel (M:=M) o m.v e L y
  have typed : ∀ w, On M m.v e L y w → Tuple M m.v w := fun _ h => h.1.1
  by_cases s : ∀ w, On M m.v e L y w → Separated M (K w)
  · by_cases t : ∃ w, On M m.v e L y w
    · obtain ⟨w,p⟩ := t
      by_cases r : ∀ v, On M m.v e L y v → Rigid M m.v v (K v)
      · exact smallLevel o (finiteCase c p r)
      unfold Rigid at r
      push Not at r
      obtain ⟨v,q,b,B,h,ne,inf⟩ := r
      have bn : b ≠ M.empty := by
        intro eq; subst b; exact ne (s v q _ h).symm
      apply IU323.concludeC
      · exact upperC l typed (support (nsmall m) p.1.1).2
          fun z f => fixed c f p (s z f) (s w p)
      · exact switching l q.1 (stable c q) (c.kernel v) h ne bn inf
    · exact smallLevel o (emptySmall fun w hw => t ⟨w,tupleAt.mp hw⟩)
  unfold Separated at s
  push Not at s
  obtain ⟨w,p,B,h,ne⟩ := s
  exact IU323.concludeX (upperX l typed) (bottom l p.1 (stable c p) (c.kernel w) h ne.symm)

end Fiber323
