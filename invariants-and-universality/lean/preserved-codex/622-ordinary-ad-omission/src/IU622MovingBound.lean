import IU622OmittedProducts
open IU16410 IU823FO Classical IU622F
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622Join
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

open IU311Internal

/-- A subset of D carrying a bijection to the product U can absorb D
when D injects into U. No tag condition is imposed on this injection. -/
theorem pull_upper {D₀ A' U g : M.obj} (labels : TagMap M g A' U)
    (upper : (native M).AtMost D₀ U) : (native M).AtMost D₀ A' := by
  obtain ⟨f,m,i⟩ := upper
  let p := fun x y => M.mem y A' ∧ read M g y = read M f x
  obtain ⟨a,on,e⟩ := map_exists D₀ (f:=fun x => pick M.empty (p x)) (by
    apply V.pick (r:=p) (V.const _)
    unfold p; fo)
  have hit (x) (hx : M.mem x D₀) : p x (read M a x) := by
    obtain ⟨y,hy,v⟩ := labels.2.2.1 _ (m.2 _ hx).1
    have t : p x y := ⟨hy,v⟩
    have q : pick M.empty (p x) = y :=
      pick_spec t (fun z hz => labels.2.1 _ _ hz.1 hy (hz.2.trans t.2.symm))
    rw [e x hx,q]
    exact t
  refine ⟨a,⟨fun _ h => (on _).mp h,fun x hx =>
    ⟨(hit x hx).1,(on _).mpr ⟨x,hx,rfl⟩⟩⟩,?_⟩
  intro x y hx hy eq
  exact i _ _ hx hy ((hit x hx).2.symm.trans ((congrArg (read M g) eq).trans (hit y hy).2))

def Stable (M : Model.{u}) (D₀ A' f Y : M.obj) :=
  (∀ x, M.mem x D₀ → ¬M.mem x A' → M.mem x Y) ∧
  (∀ x, M.mem x D₀ → M.mem x Y → M.mem (read M f x) Y)

/-- The portion moved by the map consists of the least internal stable
set containing the classes outside the restriction. -/
theorem stable_part {D₀ A' f : M.obj} (sub : M.sub A' D₀) (m : (native M).Map f D₀ A') :
    ∃ T, M.sub T D₀ ∧ Stable M D₀ A' f T ∧
      ∀ y, M.mem y A' → M.mem y T → ∃ x, M.mem x T ∧ read M f x = y := by
  obtain ⟨T,r⟩ := sep D₀ (p:=fun x => ∀ Y, Stable M D₀ A' f Y → M.mem x Y)
    (by unfold Stable; fo)
  have dom : M.sub T D₀ := fun _ t => ((r _).mp t).1
  have st : Stable M D₀ A' f T := by
    refine ⟨fun x hx e => (r _).mpr ⟨hx,fun _ h => h.1 _ hx e⟩,?_⟩
    intro x hx t
    exact (r _).mpr ⟨sub _ (m.2 _ hx).1,fun Y h => h.2 _ hx (((r x).mp t).2 Y h)⟩
  obtain ⟨B,b⟩ := sep D₀
    (p:=fun y => ¬M.mem y A' ∨ ∃ x, M.mem x T ∧ read M f x = y) (by fo)
  have smaller : M.sub B T := by
    intro y hy
    obtain ⟨d,u⟩ := (b y).mp hy
    rcases u with no|⟨x,t,rfl⟩
    · exact st.1 y d no
    · exact st.2 x (dom _ t) t
  have sb : Stable M D₀ A' f B := ⟨fun x hx e => (b _).mpr ⟨hx,.inl e⟩,
    fun x hx k => (b _).mpr ⟨sub _ (m.2 _ hx).1,.inr ⟨x,smaller _ k,rfl⟩⟩⟩
  refine ⟨T,dom,st,?_⟩
  intro y hy t
  exact (((b y).mp (((r y).mp t).2 B sb)).2).elim (fun no => (no hy).elim) id

theorem restriction_bij {D₀ A' : M.obj} (sub : M.sub A' D₀) (up : (native M).AtMost D₀ A') :
    ∃ h, (native M).Map h D₀ A' ∧ (native M).InjOn h D₀ ∧ (native M).Onto h D₀ A' := by
  obtain ⟨f,m,i⟩ := up
  obtain ⟨T,dom,s,pred⟩ := stable_part sub m
  obtain ⟨h,on,e⟩ := map_exists D₀ (f:=fun x => if M.mem x T then read M f x else x)
    (by apply V.ite <;> fo)
  refine ⟨h,⟨fun _ t => (on _).mp t,?_⟩,?_,?_⟩
  · intro x hx
    refine ⟨?_,(on _).mpr ⟨x,hx,rfl⟩⟩
    change M.mem (read M h x) A'
    rw [e x hx]
    split
    · exact (m.2 _ hx).1
    · rename_i no
      exact Classical.byContradiction fun t => no (s.1 x hx t)
  · intro x y hx hy q
    change read M h x = read M h y at q
    rw [e x hx,e y hy] at q
    by_cases a : M.mem x T <;> by_cases b : M.mem y T <;> simp only [a,b,ite_true,ite_false] at q
    · exact i _ _ hx hy q
    · exact (b (q ▸ s.2 _ hx a)).elim
    · exact (a (q.symm ▸ s.2 _ hy b)).elim
    · exact q
  · intro y hy
    by_cases b : M.mem y T
    · obtain ⟨x,t,r⟩ := pred y hy b
      exact ⟨x,dom _ t,(e _ (dom _ t)).trans ((ite_eq_left t).trans r)⟩
    · exact ⟨y,sub _ hy,(e _ (sub _ hy)).trans (ite_eq_right b)⟩

theorem inverse_equiv {D₀ A' h : M.obj} (m : (native M).Map h D₀ A')
    (i : (native M).InjOn h D₀) (o : (native M).Onto h D₀ A') :
    (native M).Equinum A' D₀ := by
  obtain ⟨g,on,e⟩ := map_exists A' (f:=fun y => pick M.empty (fun x => M.atPair h x y))
    (by apply V.pick (r:=fun y x => M.atPair h x y) (V.const _); unfold Sets.atPair; fo)
  have left (x) (hx : M.mem x D₀) : read M g (read M h x) = x := by
    rw [e _ (m.2 _ hx).1]
    apply pick_spec (p:=fun z => M.atPair h z (read M h x)) (m.2 _ hx).2
    intro z hz
    obtain ⟨d,r⟩ := IU622.value (zf M) m hz
    exact i _ _ d hx r.symm
  refine ⟨g,⟨fun _ t => (on _).mp t,?_⟩,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := o _ hy
    refine ⟨?_,(on _).mpr ⟨_,hy,rfl⟩⟩
    change M.mem (read M g (read M h x)) D₀
    rw [left _ hx]; exact hx
  · intro a b ha hb eq
    obtain ⟨x,hx,rfl⟩ := o _ ha
    obtain ⟨y,hy,rfl⟩ := o _ hb
    exact congrArg (read M h) ((left x hx).symm.trans (eq.trans (left y hy)))
  · exact fun x hx => ⟨_,(m.2 _ hx).1,left x hx⟩

theorem absorb {D₀ A' U g : M.obj} (sub : M.sub A' D₀) (labels : TagMap M g A' U)
    (upper : (native M).AtMost D₀ U) : (native M).Equinum A' D₀ := by
  obtain ⟨_,m,i,o⟩ := restriction_bij sub (pull_upper labels upper)
  exact inverse_equiv m i o

end IU622Join
