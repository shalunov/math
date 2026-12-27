import IU13BModelPreimage

/-! Internal construction of the two topologies and their Borel events.
The intersection used for generation ranges over model objects. -/
namespace IU13B.ModelBT
open IU16410 IU16410.ZFCModel
universe u

variable (M : ZFCModel.{u})

theorem cantor_topology :
    ∃ t, ∀ U, M.mem U t ↔ CantorOpen M U := by
  let X := M.power M.omega
  obtain ⟨t,h⟩ := M.cut (M.power X) (push M.omega (M.env X))
    (fun s => ∀ x, M.mem x (s 0) → ∃ n, M.mem n (s 1) ∧ ∀ y, M.mem y (s 2) →
      (∀ k, M.mem k n → (M.mem k x ↔ M.mem k y)) → M.mem y (s 0))
    (by int16410)
  exact ⟨t,fun U => (h U).trans (and_congr (M.laws.power_spec X U) Iff.rfl)⟩

theorem line_topology (L : Line M) :
    ∃ t, ∀ U, M.mem U t ↔ L.Open U := by
  obtain ⟨t,h⟩ := M.cut (M.power L.X) (push L.X (M.env L.order))
    (fun s => ∀ x, M.mem x (s 0) →
      ∃ a b, M.mem a (s 1) ∧ M.mem b (s 1) ∧ M.atPair (s 2) a x ∧ M.atPair (s 2) x b ∧
        ∀ y, M.mem y (s 1) → M.atPair (s 2) a y → M.atPair (s 2) y b → M.mem y (s 0))
    (by int16410)
  exact ⟨t,fun U => (h U).trans (and_congr (M.laws.power_spec L.X U) Iff.rfl)⟩

/-- A parameterized version allows the ordinal coding omega to be supplied
through the environment in first-order Separation. -/
def ClosedEvents (X o b : M.obj) : Prop :=
  (∀ E, M.mem E b → M.sub E X) ∧ M.mem X b ∧
  (∀ E, M.mem E b → ∃ F, M.mem F b ∧ ∀ x, M.mem x F ↔ M.mem x X ∧ ¬M.mem x E) ∧
  ∀ e, M.Map e o b → ∃ U, M.mem U b ∧
    ∀ x, M.mem x U ↔ ∃ i V, M.mem i o ∧ M.atPair e i V ∧ M.mem x V

theorem closed_events_iff (X b : M.obj) :
    ClosedEvents M X M.omega b ↔ SigmaOn M X b := by
  constructor
  · rintro ⟨s,h,c,w⟩
    refine ⟨s,h,c,fun e he => ?_⟩
    obtain ⟨U,m,k⟩ := w _ he
    refine ⟨U,m,fun x => (k x).trans ?_⟩
    exact ⟨fun ⟨i,_,hi,v,a⟩ => ⟨i,hi,(map_at he v).symm ▸ a⟩,
      fun ⟨i,hi,a⟩ => ⟨i,_,hi,(he.2 _ hi).2,a⟩⟩
  · intro S
    refine ⟨S.sets,S.full,S.compl,fun e he => ?_⟩
    obtain ⟨U,m,k⟩ := S.union _ he
    refine ⟨U,m,fun x => (k x).trans ?_⟩
    exact ⟨fun ⟨i,hi,a⟩ => ⟨i,_,hi,(he.2 _ hi).2,a⟩,
      fun ⟨i,_,hi,v,a⟩ => ⟨i,hi,(map_at he v).symm ▸ a⟩⟩

theorem generated {X t : M.obj} (ht : ∀ V, M.mem V t → M.sub V X) :
    ∃ b, Generated M X t b := by
  obtain ⟨b,H⟩ := M.cut (M.power X) (push X (push M.omega (M.env t)))
    (fun a => ∀ s, ClosedEvents M (a 1) (a 2) s → M.sub (a 3) s → M.mem (a 0) s)
    (by unfold ClosedEvents; sets16410)
  have h (V) : M.mem V b ↔ M.sub V X ∧ ∀ s, SigmaOn M X s → M.sub t s → M.mem V s := by
    rw [H,M.laws.power_spec]
    apply and_congr Iff.rfl
    exact forall_congr' fun s => imp_congr (closed_events_iff M X s) Iff.rfl
  have least (s) (hs : SigmaOn M X s) (a : M.sub t s) : M.sub b s :=
    fun V m => ((h _).mp m).2 s hs a
  have sub (V) (hv : M.mem V b) : M.sub V X := ((h V).mp hv).1
  refine ⟨b,⟨⟨sub,(h _).mpr ⟨fun _ hx => hx,fun _ hs _ => hs.full⟩,?_,?_⟩,
    fun V hv => (h _).mpr ⟨ht _ hv,fun _ _ a => a V hv⟩,least⟩⟩
  · intro E he
    obtain ⟨F,hF⟩ := M.cut X (M.env E) (fun a => ¬M.mem (a 0) (a 1)) (by int16410)
    refine ⟨F,(h F).mpr ⟨fun _ hx => ((hF _).mp hx).1,fun s hs a => ?_⟩,hF⟩
    obtain ⟨W,m,w⟩ := hs.compl _ (least s hs a _ he)
    have eq : W = F := M.laws.ext _ _ fun x => (w x).trans (hF x).symm
    exact eq ▸ m
  · intro e he
    obtain ⟨U,hu,u⟩ := union_set he sub
    refine ⟨U,(h _).mpr ⟨hu,fun s hs a => ?_⟩,u⟩
    have he' : M.Map e M.omega s :=
      ⟨he.1,fun i hi => ⟨least s hs a _ (he.2 _ hi).1,(he.2 _ hi).2⟩⟩
    obtain ⟨W,m,w⟩ := hs.union _ he'
    have eq : W = U := M.laws.ext _ _ fun x => (w x).trans (u x).symm
    exact eq ▸ m

theorem cantor_events : ∃ t b, (∀ U, M.mem U t ↔ CantorOpen M U) ∧
    Generated M (M.power M.omega) t b := by
  obtain ⟨t,top⟩ := cantor_topology M
  obtain ⟨b,B⟩ := generated M fun U h => ((top U).mp h).1
  exact ⟨t,b,top,B⟩

theorem line_events (L : Line M) : ∃ t b, (∀ U, M.mem U t ↔ L.Open U) ∧
    Generated M L.X t b := by
  obtain ⟨t,top⟩ := line_topology M L
  obtain ⟨b,B⟩ := generated M fun U h => ((top U).mp h).1
  exact ⟨t,b,top,B⟩

end IU13B.ModelBT
