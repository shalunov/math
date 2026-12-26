import IU641Play
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


def TailInvariant (M : Model.{u}) (U : M.obj) :=
  ∀ x y, M.mem x (cantor M) → M.mem y (cantor M) → E0 M x y → (M.mem x U ↔ M.mem y U)

def Forces (M : Model.{u}) (r U : M.obj) (side : Prop) :=
  M.mem r (cantor M) ∧ DenseCode M r ∧
    ∀ x, M.mem x (cantor M) → Through M r x → (M.mem x U ↔ side)

theorem block_game (M : Model.{u}) (U : M.obj) :
    ∃ W, (∀ z, M.mem z W → ∃ p q, pairPlay (M:=M) p q z) ∧
      ∀ p q : Fn M, Inside p → Inside q →
        ((∃ z, pairPlay p q z ∧ M.mem z W) ↔ M.mem (input p q).v U) := by
  let T := M.power (M.power (M.power M.omega))
  let C := M.power (M.power T)
  let test (z) := ∃ s t, z = M.ordered s t ∧ Graph (val M s) s ∧
    Graph (val M t) t ∧ M.mem (input (val M s) (val M t)).v U
  have d : D (base M) test := by
    unfold test
    apply D.ex; apply D.ex; apply D.and; · fo
    apply D.and; · fg
    apply D.and; · fg
    exact ((FnV.rd (V.last _).up).stream (FnV.rd (V.last _))).tape.v.mem (V.const _)
  obtain ⟨W,hW⟩ := sep C d
  refine ⟨W,?_,fun p q hp hq => ⟨?_,?_⟩⟩
  · intro z hz
    obtain ⟨s,t,e,a,b,_⟩ := ((hW _).mp hz).2
    exact ⟨_,_,s,t,a,b,e⟩
  · rintro ⟨z,⟨s,t,a,b,rfl⟩,hz⟩
    obtain ⟨u,v,e,_,_,h⟩ := ((hW _).mp hz).2
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) e
    rwa [a.fun_eq,b.fun_eq] at h
  · intro h
    obtain ⟨s,a⟩ := hp
    obtain ⟨t,b⟩ := hq
    refine ⟨_,⟨_,_,a,b,rfl⟩,(hW _).mpr ⟨?_,s,t,rfl,by rwa [a.fun_eq],
      by rwa [b.fun_eq],by rwa [a.fun_eq,b.fun_eq]⟩⟩
    apply (M.power_spec _ _).mpr
    intro z hz
    have hs : M.mem s T := graph_bound a
    have ht : M.mem t T := graph_bound b
    rcases (M.pair_spec _ _ _).mp hz with rfl|rfl <;>
      apply (M.power_spec _ _).mpr <;> intro w hw <;>
      rcases (M.pair_spec _ _ _).mp hw with rfl|rfl <;> assumption

/-- For invariant events a direct game yields coded dense open tests
deciding the event. The free initial block costs only an E₀ change. -/
theorem zero_one (ad : AD M) {U : M.obj} (t : TailInvariant M U) :
    (∃ r, Forces M r U True) ∨ (∃ r, Forces M r U False) := by
  obtain ⟨W,h,e⟩ := block_game M U
  rcases ad W h with ⟨s,g,a⟩|⟨s,g,a⟩
  · obtain ⟨S',rfl⟩ := g.repr
    obtain ⟨r,b,d,f⟩ := playsI M S'
    refine .inl ⟨r,b,d,?_⟩
    intro x hx u
    obtain ⟨p,q,hp,hq,l,v⟩ := f x u
    exact (t _ _ hx (real_mem _) v).trans ((e _ _ hp hq).symm.trans
      (a _ _ hp hq (by simpa only [ite_true] using l)))
  · obtain ⟨S',rfl⟩ := g.repr
    obtain ⟨r,b,d,f⟩ := playsII M S'
    refine .inr ⟨r,b,d,?_⟩
    intro x hx u
    obtain ⟨p,q,hp,hq,l,v⟩ := f x u
    exact (t _ _ hx (real_mem _) v).trans ((e _ _ hp hq).symm.trans
      (a _ _ hp hq (by simpa only [ite_false] using l)))

theorem forced_large (M : Model.{u}) {r U : M.obj} (h : Forces M r U True)
    (sub : M.sub U (cantor M)) : M.mem U (largeSets M) :=
  (large_spec M _).mpr ⟨sub,r,h.1,h.2.1,fun _ e u => (h.2.2 _ e u).mpr trivial⟩

end IU641.FO
