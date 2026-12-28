import RelayCollapseGameJoinNative
set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

def ZeroPad (V : ZFCModel.{0}) (x y : V.obj) :=
  ∀ j, V.mem j V.omega →
    (V.mem j y ↔ ∃ i, V.mem i V.omega ∧ j = V.succ i ∧ V.mem i x)

def DropBit (V : ZFCModel.{0}) (x y : V.obj) :=
  ∀ i, V.mem i V.omega →
    (V.mem i y ↔ V.mem (V.succ i) x)

theorem zeroPad_exists (V : ZFCModel.{0}) :
    ∃ f, V.Map f (V.power V.omega) (V.power V.omega) ∧
      ∀ x, V.mem x (V.power V.omega) → ZeroPad V x (V.app f x) := by
  obtain ⟨F,R⟩ := V.relate (V.power V.omega) (V.power V.omega) (V.env V.omega)
    (fun s => ∀ j, V.mem j (s 2) → (V.mem j (s 1) ↔
      ∃ i k, V.mem i (s 2) ∧ k = V.succ i ∧ k = j ∧ V.mem i (s 0))) (by sets16410)
  have r : V.Rel (V.power V.omega) (V.power V.omega) F (ZeroPad V) := by
    refine ⟨R.1,?_⟩
    intro x y hx hy
    refine (R.2 _ _ hx hy).trans ?_
    change (∀ j, V.mem j V.omega → (V.mem j y ↔
      ∃ i k, V.mem i V.omega ∧ k = V.succ i ∧ k = j ∧ V.mem i x)) ↔ ZeroPad V x y
    unfold ZeroPad
    apply forall_congr'
    intro j
    apply imp_congr Iff.rfl
    apply iff_congr Iff.rfl
    exact ⟨fun ⟨i,k,hi,e,eq,h⟩ => ⟨i,hi,eq.symm.trans e,h⟩,
      fun ⟨i,hi,e,h⟩ => ⟨i,j,hi,e,rfl,h⟩⟩
  refine ⟨F,r.map ?_⟩
  intro x hx
  obtain ⟨y,yq⟩ := V.cut V.omega (push V.omega (V.env x))
    (fun s => ∃ i, V.mem i (s 1) ∧ s 0 = V.succ i ∧ V.mem i (s 2)) (by sets16410)
  change ∀ j, V.mem j y ↔ V.mem j V.omega ∧
    ∃ i, V.mem i V.omega ∧ j = V.succ i ∧ V.mem i x at yq
  have yr := (V.laws.power_spec _ _).mpr (fun _ p => ((yq _).mp p).1)
  have yp : ZeroPad V x y := fun n h => (yq n).trans (and_iff_right h)
  refine ⟨y,yr,yp,fun z zr s => V.laws.ext _ _ ?_⟩
  intro i
  by_cases h : V.mem i V.omega
  · exact (s _ h).trans (yp _ h).symm
  exact iff_of_false (fun hz => h ((V.laws.power_spec _ _).mp zr _ hz))
    (fun hy => h ((V.laws.power_spec _ _).mp yr _ hy))

theorem dropBit_exists (V : ZFCModel.{0}) :
    ∃ f, V.Map f (V.power V.omega) (V.power V.omega) ∧
      ∀ x, V.mem x (V.power V.omega) → DropBit V x (V.app f x) := by
  obtain ⟨F,R⟩ := V.relate (V.power V.omega) (V.power V.omega) (V.env V.omega)
    (fun s => ∀ i, V.mem i (s 2) → (V.mem i (s 1) ↔
      ∃ j, j = V.succ i ∧ V.mem j (s 0))) (by sets16410)
  have r : V.Rel (V.power V.omega) (V.power V.omega) F (DropBit V) := by
    refine ⟨R.1,?_⟩
    intro x y hx hy
    refine (R.2 _ _ hx hy).trans ?_
    change (∀ i, V.mem i V.omega → (V.mem i y ↔ ∃ j, j = V.succ i ∧ V.mem j x)) ↔ DropBit V x y
    exact ⟨fun h i w => (h _ w).trans ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩,
      fun h i w => (h _ w).trans ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,rfl,h⟩ => h⟩⟩
  refine ⟨F,r.map ?_⟩
  intro x hx
  obtain ⟨y,yq⟩ := V.cut V.omega (V.env x)
    (fun s => ∃ j, j = V.succ (s 0) ∧ V.mem j (s 1)) (by sets16410)
  change ∀ i, V.mem i y ↔ V.mem i V.omega ∧ ∃ j, j = V.succ i ∧ V.mem j x at yq
  have yr := (V.laws.power_spec _ _).mpr (fun _ p => ((yq _).mp p).1)
  have yp : DropBit V x y := fun n h =>
    (yq n).trans ((and_iff_right h).trans ⟨fun ⟨_,rfl,t⟩ => t, fun t => ⟨_,rfl,t⟩⟩)
  refine ⟨y,yr,yp,fun z zr s => V.laws.ext _ _ ?_⟩
  intro i
  by_cases h : V.mem i V.omega
  · exact (s _ h).trans (yp _ h).symm
  exact iff_of_false (fun hz => h ((V.laws.power_spec _ _).mp zr _ hz))
    (fun hy => h ((V.laws.power_spec _ _).mp yr _ hy))

theorem ZeroPad.drops {x y z : V.obj} (x₀ : V.mem x (V.power V.omega))
    (z₀ : V.mem z (V.power V.omega)) (p : ZeroPad V x y) (q : DropBit V y z) : z = x := by
  apply V.laws.ext
  intro i
  by_cases hi : V.mem i V.omega
  · rw [q _ hi, p _ (V.laws.infinity.1.2 _ hi)]
    exact ⟨fun ⟨j,jw,e,h⟩ => V.succ_inj hi jw e ▸ h,
      fun h => ⟨i,hi,rfl,h⟩⟩
  exact iff_of_false (fun h => hi ((V.laws.power_spec _ _).mp z₀ _ h))
    (fun h => hi ((V.laws.power_spec _ _).mp x₀ _ h))

theorem ZeroPad.agrees {n x y a b : V.obj} (n₀ : V.mem n V.omega)
    (p : ZeroPad V x a) (q : ZeroPad V y b)
    (h : ∀ i, V.mem i n → (V.mem i x ↔ V.mem i y)) :
    ∀ j, V.mem j (V.succ n) → (V.mem j a ↔ V.mem j b) := by
  intro j j₀
  have jw := V.omega_ord.1 _ (V.laws.infinity.1.2 _ n₀) _ j₀
  rw [p _ jw,q _ jw]
  have smaller (i) (eq : j = V.succ i) : V.mem i n := by
    have ii : V.mem i j := eq.symm ▸ (V.mem_succ _ _).mpr (.inr rfl)
    rcases (V.mem_succ _ _).mp j₀ with jn|rfl
    · exact V.omega_ord.2.1 _ n₀ _ jn _ ii
    · exact ii
  exact ⟨fun ⟨i,hi,e,t⟩ => ⟨i,hi,e,(h _ (smaller _ e)).mp t⟩,
    fun ⟨i,hi,e,t⟩ => ⟨i,hi,e,(h _ (smaller _ e)).mpr t⟩⟩

theorem internal_real_compose {f g : V.obj}
    (p : V.Map f (V.power V.omega) (V.power V.omega))
    (q : V.Map g (V.power V.omega) (V.power V.omega)) :
    ∃ h, V.Map h (V.power V.omega) (V.power V.omega) ∧
      ∀ x, V.mem x (V.power V.omega) → V.app h x = V.app g (V.app f x) := by
  obtain ⟨h,r⟩ := V.relate (V.power V.omega) (V.power V.omega) (push f (V.env g))
    (fun s => ∃ y, V.atPair (s 2) (s 0) y ∧ V.atPair (s 3) y (s 1)) (by sets16410)
  change V.Rel (V.power V.omega) (V.power V.omega) h
    (fun x z => ∃ y, V.atPair f x y ∧ V.atPair g y z) at r
  obtain ⟨m,e⟩ := r.map (fun x hx => by
    have y := p.2 _ hx
    have z := q.2 _ y.1
    exact ⟨_,z.1,⟨_,y.2,z.2⟩,fun t _ ⟨f',i,j⟩ =>
      (map_at q j).symm.trans (congrArg (V.app g) (map_at p i).symm)⟩)
  exact ⟨h,m,fun x hx => by
    obtain ⟨y,i,j⟩ := e _ hx
    exact (map_at q j).symm.trans (congrArg (V.app g) (map_at p i).symm)⟩

theorem reverse_roles_native (V : ZFCModel.{0}) :
    ∃ drop, V.Map drop (V.power V.omega) (V.power V.omega) ∧
      ∀ P : V.obj → V.obj → Prop,
        (replyWinsOn V (fun x y => P y (V.app drop x)) → leadWinsOn V P) ∧
        (leadWinsOn V (fun x y => P y (V.app drop x)) → replyWinsOn V P) := by
  obtain ⟨pad,mp,rp⟩ := zeroPad_exists V
  obtain ⟨drop,md,rd⟩ := dropBit_exists V
  refine ⟨drop,md,fun P => ⟨?_,?_⟩⟩
  · rintro ⟨g,rg,win⟩
    obtain ⟨f,m,e⟩ := internal_real_compose mp rg.1
    have c : LeadCausal V f := by
      refine ⟨m,?_⟩
      intro n hn x y hx hy p
      rw [e _ hx,e _ hy]
      exact rg.2 _ hn _ _ (mp.2 _ hx).1 (mp.2 _ hy).1
        ((rp _ hx).agrees hn (rp _ hy) p)
    refine ⟨f,c,fun y hy => ?_⟩
    have py := (mp.2 _ hy).1
    have z := (rp _ hy).drops hy (md.2 _ py).1 (rd _ py)
    rw [e _ hy]
    have k := win _ py
    change P (V.app g (V.app pad y)) (V.app drop (V.app pad y)) at k
    exact Eq.mp (congrArg (P (V.app g (V.app pad y))) z) k
  · rintro ⟨f,lf,win⟩
    obtain ⟨g,m,e⟩ := internal_real_compose lf.1 md
    have c : ReplyCausal V g := by
      refine ⟨m,?_⟩
      intro n hn x y hx hy p
      rw [e _ hx,e _ hy,rd _ (lf.1.2 _ hx).1 _ hn,rd _ (lf.1.2 _ hy).1 _ hn]
      exact lf.2 _ (V.laws.infinity.1.2 _ hn) _ _ hx hy p
    exact ⟨g,c,fun x hx => (e _ hx).symm ▸ win _ hx⟩

end IU13B2.Dyadic.InternalTree.Loom
