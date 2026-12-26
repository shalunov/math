import IU882Arrays
open IU16410 IU823FO Classical
noncomputable section
namespace IU882
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {X Y Z U W L A B : M.obj}

/-- Internal members witness largeness. No arbitrary family of witnesses
is selected when the quantifiers are iterated. -/
def Big (M : Model.{u}) (U : M.obj) (p : M.obj → Prop) :=
  ∃ A, M.mem A U ∧ ∀ x, M.mem x A → p x

theorem dBig {Γ : Type u} {G : Ctx M Γ} (U : M.obj)
    {p : Γ → M.obj → Prop} (d : D G.up (fun a => p a.1 a.2)) :
    D G (fun a => Big M U (p a)) := by
  unfold Big
  apply D.ex
  apply D.and ((V.last _).mem (V.const _))
  apply D.all
  apply D.imp ((V.last _).mem (V.last _).up)
  apply D.pull (r:=fun a : (Γ × M.obj) × M.obj => (a.1.1,a.2)) d
  intro t ht
  rcases ht with rfl|⟨x,hx,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_,.inr ⟨x,hx,rfl⟩,rfl⟩

theorem Ultra.sub (h : Ultra M X U) : M.mem A U → M.sub A X := h.1 _
theorem Ultra.top (h : Ultra M X U) : M.mem X U := h.2.1
theorem Ultra.bot (h : Ultra M X U) : ¬ M.mem M.empty U := h.2.2.1

theorem Ultra.up (h : Ultra M X U) (a : M.mem A U) (b : M.sub B X)
    (s : M.sub A B) : M.mem B U := h.2.2.2.1 A A B a a b fun x u _ => s x u

theorem Ultra.big_iff (h : Ultra M X U) (a : M.sub A X) :
    Big M U (fun x => M.mem x A) ↔ M.mem A U :=
  ⟨fun ⟨_,k,l⟩ => h.up k a l,fun e => ⟨A,e,fun _ => id⟩⟩

variable {p q r : M.obj → Prop}
theorem Ultra.all (h : Ultra M X U) (f : ∀ x, M.mem x X → p x) :
    Big M U p := ⟨_,h.top,f⟩
theorem Ultra.witness (h : Ultra M X U) (e : Big M U p) : ∃ x, M.mem x X ∧ p x := by
  obtain ⟨a,u,f⟩ := e
  by_cases k : ∃ x, M.mem x a
  · obtain ⟨x,t⟩ := k
    exact ⟨x,h.sub u _ t,f x t⟩
  · have eq := M.ext a M.empty fun x => ⟨fun t => (k ⟨x,t⟩).elim,fun t => (M.empty_spec x t).elim⟩
    exact (h.bot (eq ▸ u)).elim

theorem Ultra.combine (h : Ultra M X U) (a : Big M U p) (b : Big M U q)
    (k : ∀ x, M.mem x X → p x → q x → r x) : Big M U r := by
  obtain ⟨s,hs,e⟩ := a
  obtain ⟨t,ht,f⟩ := b
  obtain ⟨c,g⟩ := sep s ((V.root M).mem (V.const t))
  have sub : M.sub c X := fun x hx => h.sub hs _ ((g x).mp hx).1
  exact ⟨c,h.2.2.2.1 _ _ _ hs ht sub (fun x u v => (g x).mpr ⟨u,v⟩),
    fun x l => k _ (sub x l) (e _ ((g x).mp l).1) (f _ ((g x).mp l).2)⟩

theorem Ultra.mono (h : Ultra M X U) (a : Big M U p)
    (k : ∀ x, M.mem x X → p x → q x) : Big M U q :=
  h.combine a a fun x l t _ => k x l t

theorem Ultra.decide (h : Ultra M X U) (d : D (base M) p) :
    Big M U p ∨ Big M U (fun x => ¬ p x) := by
  obtain ⟨a,e⟩ := sep X d
  rcases h.2.2.2.2 a (fun x v => ((e x).mp v).1) with l|⟨b,l,f⟩
  · exact .inl ⟨a,l,fun x k => ((e x).mp k).2⟩
  · exact .inr ⟨b,l,fun x k u => f x k ((e x).mpr ⟨h.sub l x k,u⟩)⟩

def diff (M : Model.{u}) (X A : M.obj) := collect M fun x => M.mem x X ∧ ¬ M.mem x A
theorem diff_spec (X A x) : M.mem x (diff M X A) ↔ M.mem x X ∧ ¬ M.mem x A :=
  collect_spec _ (sep X ((V.root M).mem (V.const A)).neg) x
theorem inv_spec (X f A x) : M.mem x (inv M X f A) ↔ M.mem x X ∧ M.mem (read M f x) A :=
  collect_spec _ (sep X (((V.const f).rd (V.root M)).mem (V.const A))) x
theorem inv_sub (X f A) : M.sub (inv M X f A) X :=
  fun _ h => ((inv_spec _ _ _ _).mp h).1

theorem makeUltra (X : M.obj) (t : M.obj → Prop) (d : D (base M) t)
    (top : t X) (bot : ¬ t M.empty)
    (inter : ∀ A B S, t A → t B → (∀ x, M.mem x A → M.mem x B → M.mem x S) → t S)
    (dec : ∀ A, t A ∨ t (diff M X A)) :
    ∃ U, Ultra M X U ∧ ∀ A, M.sub A X → (M.mem A U ↔ t A) := by
  obtain ⟨U,e⟩ := sep (M.power X) d
  have spec (A) : M.mem A U ↔ M.sub A X ∧ t A := by rw [e,M.power_spec]
  refine ⟨U,⟨fun _ k => ((spec _).mp k).1,(spec X).mpr ⟨fun _ => id,top⟩,
    fun h => bot ((spec _).mp h).2,?_,?_⟩,fun _ l => (spec _).trans (and_iff_right l)⟩
  · exact fun a b s ha hb hs k => (spec s).mpr
      ⟨hs,inter a b s ((spec _).mp ha).2 ((spec _).mp hb).2 k⟩
  · intro a ha
    rcases dec a with h|h
    · exact .inl ((spec _).mpr ⟨ha,h⟩)
    · exact .inr ⟨_,(spec _).mpr ⟨fun x k => ((diff_spec _ _ _).mp k).1,h⟩,
        fun x k => ((diff_spec _ _ _).mp k).2⟩

theorem push_along {f} (h : Ultra M X U) (m : Maps M X Y f) :
    ∃ W, Ultra M Y W ∧ ∀ A, M.sub A Y → (M.mem A W ↔ M.mem (inv M X f A) U) := by
  let t := fun A => Big M U fun x => M.mem (read M f x) A
  have d : D (base M) t := by unfold t; apply dBig; iq
  obtain ⟨W,w,e⟩ := makeUltra Y t d (h.all m.2)
    (fun k => by obtain ⟨x,_,v⟩ := h.witness k; exact M.empty_spec _ v)
    (fun _ _ _ u v k => h.combine u v (fun _ _ => k _)) (by
      intro A
      rcases h.decide (((V.const f).rd (V.root M)).mem (V.const A)) with g|g
      · exact .inl g
      · exact .inr (h.mono g fun x l k => (diff_spec _ _ _).mpr ⟨m.2 x l,k⟩))
  refine ⟨W,w,fun A s => (e A s).trans ?_⟩
  rw [← h.big_iff (inv_sub _ _ _)]
  exact ⟨fun k => h.mono k fun _ u v => (inv_spec _ _ _ _).mpr ⟨u,v⟩,
    fun k => h.mono k fun _ _ v => ((inv_spec _ _ _ _).mp v).2⟩

theorem Projects.trans (a : Projects M X U Y W) (b : Projects M Y W Z L) :
    Projects M X U Z L := by
  obtain ⟨f,hf,e⟩ := a
  obtain ⟨g,hg,k⟩ := b
  obtain ⟨p,hp,j⟩ := compose hf hg
  refine ⟨p,hp,fun A s => ?_⟩
  have eq : inv M X p A = inv M X f (inv M Y g A) := by
    apply M.ext
    intro x
    rw [inv_spec,inv_spec,inv_spec]
    apply and_congr_right
    intro hx
    rw [j _ hx,and_iff_right (hf.2 x hx)]
  rw [eq,k A s,e _ (inv_sub _ _ _)]

theorem reverse_of_inj {f} (m : Maps M X Y f) (j : inj M X f) {p} (hp : M.mem p X)
    (e : ∀ A, M.sub A Y → (M.mem A W ↔ M.mem (inv M X f A) U)) : Projects M Y W X U := by
  obtain ⟨g,hg,l,_⟩ := extend_inverse m j hp
  refine ⟨g,hg,fun A s => ?_⟩
  have eq : inv M X f (inv M Y g A) = A := by
    apply M.ext
    intro x
    rw [inv_spec,inv_spec]
    exact ⟨fun ⟨hx,_,t⟩ => by rwa [l _ hx] at t,
      fun t => ⟨s x t,m.2 _ (s x t),by rwa [l _ (s x t)]⟩⟩
  rw [e _ (inv_sub _ _ _),eq]
end IU882
