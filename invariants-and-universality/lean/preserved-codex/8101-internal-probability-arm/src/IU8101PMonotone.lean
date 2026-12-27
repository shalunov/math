import IU8101PLayerUp
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

def ChainLimit (M : Model.{u}) (G E : M.obj) := UpLimit M G E ∨ DownLimit M G E

def MonotoneFamily (M : Model.{u}) (S : M.obj) :=
  (∀ E, M.mem E (ClopenSpace M) → M.mem E S) ∧
  ∀ G E, (∀ i : N M, Native M (read M G i.v) ∧ M.mem (read M G i.v) S) →
    Native M E → ChainLimit M G E → M.mem E S

def Generated (M : Model.{u}) (E : M.obj) :=
  Native M E ∧ ∀ S, MonotoneFamily M S → M.mem E S

variable {E F G : M.obj}

theorem generatedD {E : Γ → M.obj} (v : V A E) : D A (fun t => Generated M (E t)) := by
  unfold Generated MonotoneFamily Native ChainLimit UpLimit DownLimit Increasing Decreasing Joins Falls Sets.sub
  fo

theorem clopen_native (b : InternallyClopen M E) : Native M E :=
  actualBorel_open ⟨b.1,by obtain ⟨n,l⟩ := b.2;exact tapeLocal_open l⟩

theorem generated_clopen (b : InternallyClopen M E) : Generated M E :=
  ⟨clopen_native b,fun _ s => s.1 _ ((clopenSpace_spec _).mpr b)⟩

theorem generated_limit (g : ∀ i : N M, Generated M (read M G i.v)) (e : Native M E)
    (h : ChainLimit M G E) : Generated M E :=
  ⟨e,fun _ s => s.2 _ _ (fun i => ⟨(g i).1,(g i).2 _ s⟩) e h⟩

theorem Generated.induct {P : M.obj → Prop} (e : Generated M E)
    (d : ∀ {Δ : Type u} {W : Ctx M Δ} {x : Δ → M.obj}, V W x → D W (fun t => P (x t)))
    (c : ∀ Y, InternallyClopen M Y → P Y)
    (l : ∀ H Y, (∀ i : N M, Native M (read M H i.v) ∧ P (read M H i.v)) →
      Native M Y → ChainLimit M H Y → P Y) : P E := by
  obtain ⟨S,s⟩ := sep (ActualBorel M) (d (V.root M))
  apply And.right ((s E).mp (e.2 _ (show MonotoneFamily M S from ?_)))
  constructor
  · intro Y y
    have b := (clopenSpace_spec Y).mp y
    exact (s Y).mpr ⟨clopen_native b,c Y b⟩
  intro H Y g y a
  exact (s Y).mpr ⟨y,l H Y (fun i => (s _).mp (g i).2) y a⟩

theorem diff_limit_left (F : M.obj) {H : M.obj}
    (r : ∀ i : N M, read M H i.v = ClopenDiff M (read M G i.v) F)
    (l : ChainLimit M G E) : ChainLimit M H (ClopenDiff M E F) := by
  rcases l with a|a
  · left
    constructor
    · intro i j u x
      rw [r,r,clopenDiff_spec,clopenDiff_spec]
      exact fun t => ⟨a.1 i j u _ t.1,t.2⟩
    intro z
    rw [clopenDiff_spec,a.2]
    simp only [r,clopenDiff_spec]
    exact ⟨fun ⟨⟨i,t⟩,b⟩ => ⟨i,t,b⟩,fun ⟨i,t,b⟩ => ⟨⟨i,t⟩,b⟩⟩
  right
  constructor
  · intro i j u x
    rw [r,r,clopenDiff_spec,clopenDiff_spec]
    exact fun t => ⟨a.1 i j u _ t.1,t.2⟩
  intro z
  rw [clopenDiff_spec,a.2]
  simp only [r,clopenDiff_spec]
  exact ⟨fun t i => ⟨t.1 i,t.2⟩,fun t => ⟨fun i => (t i).1,(t 0).2⟩⟩

theorem diff_limit_right (F : M.obj) {H : M.obj}
    (r : ∀ i : N M, read M H i.v = ClopenDiff M F (read M G i.v))
    (l : ChainLimit M G E) : ChainLimit M H (ClopenDiff M F E) := by
  rcases l with a|a
  · right
    constructor
    · intro i j u x
      rw [r,r,clopenDiff_spec,clopenDiff_spec]
      exact fun t => ⟨t.1,fun k => t.2 (a.1 i j u _ k)⟩
    intro z
    rw [clopenDiff_spec,a.2]
    simp only [r,clopenDiff_spec,not_exists]
    exact ⟨fun t i => ⟨t.1,t.2 i⟩,fun t => ⟨(t 0).1,fun i => (t i).2⟩⟩
  left
  constructor
  · intro i j u x
    rw [r,r,clopenDiff_spec,clopenDiff_spec]
    exact fun t => ⟨t.1,fun k => t.2 (a.1 i j u _ k)⟩
  intro z
  rw [clopenDiff_spec,a.2]
  simp only [r,clopenDiff_spec,not_forall]
  exact ⟨fun ⟨t,i,b⟩ => ⟨i,t,b⟩,fun ⟨i,t,b⟩ => ⟨t,i,b⟩⟩

theorem local_diff {n : N M} (e : TapeLocal M E n) (f : TapeLocal M F n) :
    TapeLocal M (ClopenDiff M E F) n := by
  intro x y h
  rw [clopenDiff_spec,clopenDiff_spec,e x y h,f x y h]

theorem generated_diff (e : Generated M E) (f : Generated M F) :
    Generated M (ClopenDiff M E F) := by
  refine e.induct (P:=fun Y => Generated M (ClopenDiff M Y F))
    (fun v => generatedD (vClopenDiff v (V.const _))) ?_ ?_
  · intro Y y
    refine f.induct (P:=fun Z => Generated M (ClopenDiff M Y Z))
      (fun v => generatedD (vClopenDiff (V.const _) v)) ?_ ?_
    · intro Z z
      obtain ⟨n,b⟩ := y.2
      obtain ⟨m,c⟩ := z.2
      exact generated_clopen ⟨fun _ k => y.1 _ ((clopenDiff_spec _ _ _).mp k).1,
        plus n m,local_diff (tapeLocal_mono b (leP _ _)) (tapeLocal_mono c (leQ _ _))⟩
    intro H Z g z h
    let T := tab M M.omega fun i => ClopenDiff M Y (read M H i)
    have r (i : N M) : read M T i.v = ClopenDiff M Y (read M H i.v) :=
      (tab_spec _ (vClopenDiff (V.const Y) ((V.const H).rd (V.root M)))).2 _ i.ok
    exact generated_limit (fun i => by rw [r];exact (g i).2)
      (borel_diff_two (clopen_native y) z) (diff_limit_right Y r h)
  intro H Y g y h
  let T := tab M M.omega fun i => ClopenDiff M (read M H i) F
  have r (i : N M) : read M T i.v = ClopenDiff M (read M H i.v) F :=
    (tab_spec _ (vClopenDiff ((V.const H).rd (V.root M)) (V.const _))).2 _ i.ok
  exact generated_limit (fun i => by rw [r];exact (g i).2)
    (borel_diff_two y f.1) (diff_limit_left F r h)

end IU8101.FO.Probability
