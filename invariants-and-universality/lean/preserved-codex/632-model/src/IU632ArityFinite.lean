import IU632Pattern

/-! Finite pigeonhole and adjoining one point, for sets and graphs of M. -/
namespace InvariantsUniversality.Chapter6.InternalJ
open IU823FO Classical
noncomputable section
universe u
variable {M : Model.{u}} {A B C : M.obj}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500

theorem Equinumerous.reads (h : Equinumerous M A B) :
    ∃ f, (∀ x, M.mem x A → M.mem (read M f x) B) ∧
      (∀ x y, M.mem x A → M.mem y A → read M f x = read M f y → x = y) ∧
      ∀ y, M.mem y B → ∃ x, M.mem x A ∧ read M f x = y := by
  obtain ⟨f,hf,u⟩ := h
  have act x (hx : M.mem x A) : M.mem (read M f x) B ∧ app M.mem f x (read M f x) := by
    obtain ⟨b,⟨hb,he⟩,_⟩ := hf.2 x hx
    rw [read_spec hf he]
    exact ⟨hb,he⟩
  refine ⟨f,fun x hx => (act x hx).1,?_,?_⟩
  · intro x y hx hy e
    exact (u _ (act y hy).1).unique ⟨hx,e ▸ (act x hx).2⟩ ⟨hy,(act y hy).2⟩
  · intro y hy
    obtain ⟨x,⟨hx,hxy⟩,_⟩ := u y hy
    exact ⟨x,hx,read_spec hf hxy⟩

theorem Equinumerous.of_definable {f : M.obj → M.obj} (d : V (base M) f)
    (m : ∀ x, M.mem x A → M.mem (f x) B)
    (inj : ∀ x y, M.mem x A → M.mem y A → f x = f y → x = y)
    (onto : ∀ y, M.mem y B → ∃ x, M.mem x A ∧ f x = y) : Equinumerous M A B := by
  obtain ⟨g,hg,he⟩ := graph_exists_on (M:=M) A (B:=fun y => M.mem y B) d m
  refine ⟨g,hg,fun y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := onto y hy
  refine ⟨x,⟨hx,he x hx⟩,?_⟩
  rintro z ⟨hz,hzx⟩
  exact inj z x hz hx ((read_spec hg (he z hz)).symm.trans (read_spec hg hzx))

theorem Equinumerous.symm (h : Equinumerous M A B) : Equinumerous M B A := by
  obtain ⟨f,m,inj,onto⟩ := h.reads
  let F := fun y => pick M.empty fun x => M.mem x A ∧ read M f x = y
  have d : V (base M) F := by
    apply V.pick (r:=fun y x => M.mem x A ∧ read M f x = y) (V.const _)
    fo
  have inv x (hx : M.mem x A) : F (read M f x) = x := by
    apply pick_spec (p:=fun z => M.mem z A ∧ read M f z = read M f x) ⟨hx,rfl⟩
    exact fun z hz => inj z x hz.1 hx hz.2
  apply Equinumerous.of_definable d
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := onto y hy
    rwa [inv x hx]
  · intro y z hy hz e
    obtain ⟨a,ha,rfl⟩ := onto y hy
    obtain ⟨b,hb,rfl⟩ := onto z hz
    rw [inv a ha,inv b hb] at e
    exact congrArg (read M f) e
  · exact fun x hx => ⟨_,m x hx,inv x hx⟩

theorem Equinumerous.trans (h : Equinumerous M A B) (k : Equinumerous M B C) :
    Equinumerous M A C := by
  obtain ⟨f,m,i,o⟩ := h.reads
  obtain ⟨g,n,j,p⟩ := k.reads
  apply Equinumerous.of_definable ((V.const g).rd ((V.const f).rd (V.root M)))
  · exact fun x hx => n _ (m _ hx)
  · exact fun x y hx hy e => i x y hx hy (j _ _ (m x hx) (m y hy) e)
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := p z hz
    obtain ⟨x,hx,rfl⟩ := o y hy
    exact ⟨x,hx,rfl⟩

variable {n k : N M}

/-- Delete the last input. If an earlier input hit the last target, move
its value to the newly freed target. -/
private theorem drop_last {t : M.obj} (h : InjTuple M (S k) (S n).v t) :
    ∃ u, InjTuple M k n.v u := by
  let a := read M t k.v
  let F := fun x => if read M t x = n.v then a else read M t x
  have d : V (base M) F := V.ite (((V.const t).rd (V.root M)).eq (V.const n.v))
    (V.const a) ((V.const t).rd (V.root M))
  have old x (hx : M.mem x k.v) : M.mem x (S k).v := (mem_succ M _ _).mpr (.inl hx)
  have avoid x (hx : M.mem x k.v) : read M t x ≠ a :=
    fun e => mem_irrefl M _ ((h.2 x k.v (old x hx) (next k) e) ▸ hx)
  have mem x (hx : M.mem x k.v) : M.mem (F x) n.v := by
    unfold F
    split
    next e =>
      exact ((mem_succ M _ _).mp (Slot.entry h.1 (next k)).1).resolve_right
        (fun q => avoid x hx (e.trans q.symm))
    next e => exact ((mem_succ M _ _).mp (Slot.entry h.1 (old x hx)).1).resolve_right e
  apply Double.embed d mem
  intro x y hx hy e
  apply h.2 x y (old x hx) (old y hy)
  unfold F at e
  split at e <;> rename_i ex <;> split at e <;> rename_i ey
  · exact ex.trans ey.symm
  · exact (avoid y hy e.symm).elim
  · exact (avoid x hx e).elim
  · exact e

theorem tuple_bound {n k : N M} {t : M.obj} (h : InjTuple M k n.v t) : k ≤ n := by
  apply D.ind (r:=fun m => ∀ i : N M, ∀ u, InjTuple M i m.v u → i ≤ m) _ _ _ n k t h
  · unfold InjTuple graph ExistsUnique
    simp only [op_iff,app_iff]
    fo
  · intro i u hu
    rcases casesN i with rfl|⟨j,rfl⟩
    · exact refl _
    · exact (M.empty_spec _ (Slot.entry hu.1 (next j)).1).elim
  · intro m ih i u hu
    rcases casesN i with rfl|⟨j,rfl⟩
    · exact zle _
    obtain ⟨v,hv⟩ := drop_last hu
    exact monoS (ih j v hv)

theorem Equinumerous.bound (e : Equinumerous M k.v A) (s : sub M.mem A n.v) : k ≤ n := by
  obtain ⟨f,m,i,_⟩ := e.reads
  obtain ⟨g,hg⟩ := Double.embed ((V.const f).rd (V.root M)) (fun x hx => s _ (m x hx)) i
  exact tuple_bound (t:=g) hg

end
end InvariantsUniversality.Chapter6.InternalJ
