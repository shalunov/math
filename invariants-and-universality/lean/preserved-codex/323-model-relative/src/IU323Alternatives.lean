import IU323Bound
import IU323Size
open IU16410 IU823FO Classical
noncomputable section
namespace IU323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : M.obj} {f g : Γ → M.obj}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500
variable {I : Type} [Finite I] {n : Nat}
variable {T : Type} {t : T} {G : CE.System T} {s r : Fin n → M.obj}

variable {o : Bool} {P : (Fin n → M.obj) → Prop}

theorem residual (l : Level M o P a) (g : Rule M G t P)
    (hs : Point M s) (p : P s) (h : ∀ r, Point M r → P r → ¬ Collapse M G t r)
    (k : ¬ Emb M (C M) a) : FiniteIn M a := by
  let R := fun (w : Mark M G t s) z =>
    ∃ v : Fin n → M.obj, Point M v ∧ P v ∧ marked M G t s v w ∧ pack M o v = z
  have m (w : Mark M G t s) : Few M (R w) := by
    by_cases e : ∃ z, R w z
    · obtain ⟨_,r,hr,d,u,_⟩ := e
      apply (markFew hr u (excFinite l g hr d (h _ hr d) k) o).mono
      exact fun _ ⟨v,hv,_,j,t⟩ => ⟨v,hv,j,t⟩
    · exact (fewOne M.empty).mono fun _ j => (e ⟨_,j⟩).elim
  apply (fewUnion m).mono
  intro z hz
  obtain ⟨r,hr,q,rfl⟩ := (l z).mp hz
  obtain ⟨w,u⟩ := markExists ((g _ _ hs hr p).mp q)
  exact ⟨w,r,hr,q,u,rfl⟩

/-- A single answer level of a fixed arity and tag. Every cardinal comparison
is witnessed by a graph in the same model as the level. -/
theorem levelSizes (l : Level M o P a) (g : Rule M G t P) : Alternatives M a := by
  by_cases big : ∃ s, Point M s ∧ P s ∧ Collapse M G t s
  · obtain ⟨v,hv,p,c⟩ := big
    apply concludeX _ (bottomLower l g hv p c)
    apply upperX o n
    intro z hz
    obtain ⟨r,hr,_,k⟩ := (l z).mp hz
    exact ⟨r,hr.1,k⟩
  have h : ∀ s, Point M s → P s → ¬ Collapse M G t s :=
    fun s hs p d => big ⟨s,hs,p,d⟩
  by_cases ne : ∃ s, Point M s ∧ P s
  · obtain ⟨v,hv,p⟩ := ne
    by_cases k : Emb M (C M) a
    · apply concludeC _ k
      apply upperC o n (smSupport hv.1)
      intro z hz
      obtain ⟨r,hr,q,u⟩ := (l z).mp hz
      exact ⟨r,hr.1,common (h r hr q) (h v hv p) ((g r v hr hv q).mp p),u⟩
    · have f := residual l g hv p h k
      exact ⟨.inl f,fun m => m.2 f⟩
  · have f : FiniteIn M a := by
      refine ⟨0,M.empty,fun z hz => ?_⟩
      obtain ⟨r,hr,q,_⟩ := (l z).mp hz
      exact (ne ⟨r,hr,q⟩).elim
    exact ⟨.inl f,fun m => m.2 f⟩

end IU323
