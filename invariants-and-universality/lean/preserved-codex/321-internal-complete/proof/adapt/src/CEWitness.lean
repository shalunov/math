import CETape
open IU16410 IU823FO Classical
noncomputable section
namespace CE321.Bridge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

variable {d n m w v r : M.obj}

def trc (M : Model.{u}) (n w d : M.obj) := cut M n fun i => ∀ x, M.mem x d → M.mem x (read M w i)
theorem dtrc (u : V A f) (v : V A g) (t : V A h) :
    V A (fun x => trc M (f x) (g x) (h x)) := by unfold trc; pf
theorem trc_at (n w d : M.obj) : IU311Internal.Meet M n w d (trc M n w d) :=
  fun _ => mem_cut _ (by pf) _
theorem trc_uni (n w d a : M.obj) : IU311Internal.Meet M n w d a ↔ a = trc M n w d :=
  ⟨fun H => M.ext _ _ fun i => (H i).trans (trc_at n w d i).symm,by rintro rfl; exact trc_at _ _ _⟩
theorem trc_sub (n w d : M.obj) : M.sub (trc M n w d) n :=
  fun _ h => ((trc_at _ _ _ _).mp h).1
theorem trc_nil (n w : M.obj) : trc M n w M.empty = n := by
  apply M.ext; intro i; rw [trc_at]
  exact ⟨And.left,fun e => ⟨e,fun _ h => (M.empty_spec _ h).elim⟩⟩
theorem trc_un (n w d r : M.obj) :
    trc M n w (un M d r) = cap M (trc M n w d) (trc M n w r) := by
  apply M.ext; intro i; rw [mem_cap,trc_at,trc_at,trc_at]
  constructor
  · rintro ⟨h,g⟩; exact ⟨⟨h,fun _ e => g _ ((mem_un _ _ _).mpr (.inl e))⟩,
      h,fun _ e => g _ ((mem_un _ _ _).mpr (.inr e))⟩
  rintro ⟨⟨h,g⟩,_,t⟩
  exact ⟨h,fun x e => ((mem_un _ _ _).mp e).elim (g x) (t x)⟩
theorem trc_one (n w x : M.obj) :
    trc M n w (M.singleton x) = col M n w x := by
  apply M.ext; intro i; rw [mem_col,trc_at]
  apply and_congr_right; intro _
  exact ⟨fun h => h _ ((M.pair_spec _ _ _).mpr (.inl rfl)),fun h _ e =>
    ((M.pair_spec _ _ _).mp e).elim (fun u => u.symm ▸ h) (fun u => u.symm ▸ h)⟩

def PairTrace (M : Model.{u}) (n m w v x y : M.obj) :=
  (x = M.empty ∧ y = M.empty) ∨ ∃ d, Small M d ∧ M.sub d (M.power M.omega) ∧
    x = trc M n w d ∧ y = trc M m v d

theorem pairTrace (n m w v x y : M.obj) :
    M.atPair (joint M n m w v) x y ↔ PairTrace M n m w v x y := by
  let r := rel M (M.power n) (M.power m) (PairTrace M n m w v)
  have eq (x y) : M.atPair r x y ↔ PairTrace M n m w v x y := by
    unfold r
    rw [at_rel _ _ _ _ (by unfold PairTrace trc; pf),M.power_spec,M.power_spec]
    refine ⟨fun h => h.2.2,fun h => ⟨?_,?_,h⟩⟩ <;>
      rcases h with ⟨rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩
    · exact emsub _
    · exact trc_sub _ _ _
    · exact emsub _
    · exact trc_sub _ _ _
  have closed : Meets M n m w v r := by
    refine ⟨(eq _ _).mpr (.inl ⟨rfl,rfl⟩),
      (eq _ _).mpr (.inr ⟨_,small_empty _,emsub _,(trc_nil _ _).symm,(trc_nil _ _).symm⟩),?_,?_⟩
    · intro a b c d h t
      apply (eq _ _).mpr
      rcases (eq _ _).mp h with ⟨rfl,rfl⟩|⟨i,s,u,rfl,rfl⟩
      · exact .inl ⟨cap_eq (emsub _),cap_eq (emsub _)⟩
      rcases (eq _ _).mp t with ⟨rfl,rfl⟩|⟨j,k,l,rfl,rfl⟩
      · left; rw [cap_symm,cap_eq (emsub _),cap_symm,cap_eq (emsub _)]; exact ⟨rfl,rfl⟩
      exact .inr ⟨_,s.union k,fun x hx => ((mem_un _ _ _).mp hx).elim (u x) (l x),
        (trc_un _ _ _ _).symm,(trc_un _ _ _ _).symm⟩
    intro z hz
    apply (eq _ _).mpr
    refine .inr ⟨_,(small_iff _).mp (IU311Internal.small_one z),?_,(trc_one _ _ _).symm,(trc_one _ _ _).symm⟩
    intro i hi; obtain rfl := ((M.pair_spec _ _ _).mp hi).elim id id
    exact (M.power_spec _ _).mpr hz
  constructor
  · exact fun H => (eq _ _).mp (((at_joint _ _ _ _ _ _).mp H).2.2 _ closed)
  have j := in_joint (M:=M) n m w v
  rintro (⟨rfl,rfl⟩|⟨d,u,t,rfl,rfl⟩)
  · exact j.1
  apply inductionSet (p:=fun z => M.atPair (joint M n m w v) (trc M n w z) (trc M m v z)) (by unfold trc; pf) u
  · rw [trc_nil,trc_nil]; exact j.2.1
  intro a z _ hz ih
  change M.atPair _ (trc M n w (un M a (M.singleton z))) (trc M m v (un M a (M.singleton z)))
  rw [trc_un,trc_un,trc_one,trc_one]
  exact j.2.2.1 _ _ _ _ ih (j.2.2.2 _ ((M.power_spec _ _).mp (t _ hz)))

theorem shape_iff (n w x : M.obj) : M.mem x (shape M n w) ↔ IU311Internal.Shape M n w x := by
  constructor
  · intro h
    obtain ⟨y,k⟩ := (projects (in_joint n n w w)).1 _ h
    rcases (pairTrace _ _ _ _ _ _).mp k with ⟨e,_⟩|⟨d,s,t,e,_⟩
    · exact .inl e
    exact .inr ⟨d,(small_iff _).mpr s,t,(trc_uni _ _ _ _).mpr e⟩
  rintro (rfl|⟨d,s,t,e⟩)
  · exact (in_shape _ _).1
  have g := (trc_uni _ _ _ _).mp e
  have j := (pairTrace (M:=M) n n w w x x).mpr (.inr ⟨d,(small_iff _).mp s,t,g,g⟩)
  exact ((at_joint _ _ _ _ _ _).mp j).1

theorem same_iff (n w v : M.obj) : shape M n w = shape M n v ↔ IU311Internal.EqualShape M n w v :=
  ⟨fun e z => by rw [← shape_iff,← shape_iff,e],fun h => M.ext _ _ fun z =>
    (shape_iff _ _ _).trans ((h z).trans (shape_iff _ _ _).symm)⟩

end CE321.Bridge
