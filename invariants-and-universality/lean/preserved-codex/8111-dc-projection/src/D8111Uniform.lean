import D8111Order

/-! All words die at one common stage. The domain events for
isolated branches form an actual countable family inside the model. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

variable {r : Real M} {q w v : N M}
theorem deriv_down {T : N M → Prop} (d : ∀ u t, Pre u t → T t → T u)
    (l : Pre v w) (u : deriv T w) : deriv T v := by
  obtain ⟨b,i,j,⟨x,y,z⟩,m,n⟩ := u
  exact ⟨d _ _ l b,i,j,⟨⟨l.trans x.1,llt l.1 x.2⟩,⟨l.trans y.1,llt l.1 y.2⟩,z⟩,m,n⟩

theorem downwards (t : Thin r) (p : Plays M) (q : N M) :
    ∀ v w, Pre v w → survives r (addr p) q w → survives r (addr p) q v := by
  apply (uniform_bound t).induct (P:=fun i => ∀ v w, Pre v w →
    survives r (addr p) i w → survives r (addr p) i v) _ _ q
  · unfold Internal
    apply D.allN; apply D.allN
    let m := (Num.norm (V.root M)).up.up
    let a := (Num.norm (V.last (base M))).up
    let b := Num.norm (V.last (base M).up)
    exact (D.pre a b).imp ((survivesD (RV.const r) (V.const _) m b).imp
      (survivesD (RV.const r) (V.const _) m a))
  intro a ih v w l h
  apply survive_step
  apply deriv_down _ l ((derivative_eq _ _).mp h)
  exact fun i j d x => ⟨feasible_down x.1 d,fun b g => ih b g i j d (x.2 _ g)⟩

theorem uniform_extinction (t : Thin r) (p : Plays M) (w : N M) :
    ¬deriv (stageAt r (addr p) (startState M)) w := by
  intro h
  have le : Pre (nilW M) w :=
    ⟨by rw [len_nil]; exact zle _,fun i l => (lt0 i (by rwa [len_nil] at l)).elim⟩
  exact extinction t p (downwards t p _ _ _ le (survive_step _ _ h))

theorem domain_sequence (t : Thin r) :
    ∃ G : M.obj, ExactSeq M G ∧
      (∀ i : N M, (plays M).Borel ((plays M).test (read M G i.v))) ∧
      ∀ p : Plays M, Projection r p ↔ ∃ i : N M, (plays M).test (read M G i.v) p := by
  let E := fun i : N M => event (fun z => Isolated r z (lo i) (hi i))
  have d : V (base M) (fun z => E (asN M z)) := by
    let n := (Num.norm (V.root M)).up.up
    exact eventD (A:=base M) (T:=fun z a => Isolated r a (lo (asN M z)) (hi (asN M z)))
      (isolatedD (RV.const _) (V.last _) n.lo n.hi)
  obtain ⟨G,g,k⟩ := exact_seq (f:=E) d
  refine ⟨G,g,?_,?_⟩
  · intro i Sg σ
    rw [k]
    exact ⟨_,(isolated_visible σ t (lo i) (hi i)).has,fun _ => Iff.rfl⟩
  intro p
  have e (i : N M) : (plays M).test (read M G i.v) p ↔ Isolated r (addr p) (lo i) (hi i) := by
    rw [k]
    exact event_at (isolatedD (RV.const _) (V.root _) (Num.const _) (Num.const _)) p
  rw [projection_iff t]
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨cp a b,(e _).mpr (by rwa [lo_cp,hi_cp])⟩
  rintro ⟨i,h⟩
  exact ⟨_,_,(e i).mp h⟩

end IU8111DC
