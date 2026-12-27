import IU324Meet
open IU16410 IU823FO Classical CE321
open IU322.Internal (hat space injection mem_hat mem_space roster_small roster_large)
noncomputable section
namespace IU324AD
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c x y z g D F G J : M.obj} {f h : Γ → M.obj}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

def Pos (M : Model.{u}) (a : M.obj) := ∃ x, M.mem x a
def parts (M : Model.{u}) (a : M.obj) := cut M (M.power a) (Pos M)
def cl (M : Model.{u}) (a : M.obj) := img M (parts M a) (meet M)
def above (M : Model.{u}) (a x : M.obj) := cut M a (fun y => M.sub x y)
def diff (M : Model.{u}) (a b : M.obj) := cut M a (fun y => ¬ M.mem y b)
def basis (M : Model.{u}) (c : M.obj) := cut M c (fun x =>
  ∀ D, M.sub D c → Pos M D → x = meet M D → M.mem x D)

theorem dpos (d : V A f) : IU823FO.D A (fun t => Pos M (f t)) := by unfold Pos; ob
theorem dparts (d : V A f) : V A (fun t => parts M (f t)) := dcut (dpow d) (dpos (V.last _))
theorem dcl (d : V A f) : V A (fun t => cl M (f t)) :=
  dimg (dparts d) (dmeet (V.last _))
theorem dabove (d : V A f) (k : V A h) :
    V A (fun t => above M (f t) (h t)) := dcut d (dsub k.up (V.last _))
theorem ddiff (d : V A f) (k : V A h) :
    V A (fun t => diff M (f t) (h t)) := by unfold diff; ob
syntax "mstep" : tactic
macro_rules
  | `(tactic| mstep) => `(tactic| first
    | with_reducible apply dcl | with_reducible apply dparts | with_reducible apply dpos
    | with_reducible apply dmeet | with_reducible apply dabove | with_reducible apply ddiff
    | objstep)
macro "mobj" : tactic => `(tactic| repeat' mstep)

theorem parts_iff (a x : M.obj) : M.mem x (parts M a) ↔ M.sub x a ∧ Pos M x := by
  rw [parts,mem_cut _ (dpos (V.root M)),M.power_spec]

theorem cl_iff (a x : M.obj) :
    M.mem x (cl M a) ↔ ∃ D, M.sub D a ∧ Pos M D ∧ x = meet M D := by
  rw [cl,mem_img _ (dmeet (V.root M))]
  exact exists_congr fun D => by rw [parts_iff,and_assoc]

theorem above_iff (a x y : M.obj) : M.mem y (above M a x) ↔ M.mem y a ∧ M.sub x y :=
  mem_cut _ (p:=fun y => M.sub x y) (by ob) _

theorem diff_iff (a b x : M.obj) : M.mem x (diff M a b) ↔ M.mem x a ∧ ¬ M.mem x b :=
  mem_cut _ (p:=fun y => ¬ M.mem y b) (by fo) _

theorem basis_iff (c x : M.obj) : M.mem x (basis M c) ↔ M.mem x c ∧
    ∀ D, M.sub D c → Pos M D → x = meet M D → M.mem x D := by
  unfold basis
  rw [mem_cut _ (by mobj)]

theorem basis_sub (c : M.obj) : M.sub (basis M c) c := fun _ h => ((basis_iff _ _).mp h).1

theorem cl_finite (s : Small M a) : Small M (cl M a) :=
  (s.power.down (b:=parts M a) (fun _ hx =>
    (M.power_spec _ _).mpr ((parts_iff _ _).mp hx).1)).image (dmeet (V.root M))

theorem cl_sub_hat (s : M.sub a (hat M)) : M.sub (cl M a) (hat M) := by
  intro x hx
  obtain ⟨D,k,p,rfl⟩ := (cl_iff _ _).mp hx
  exact small_meet p (subtrans k s)

theorem single (x y : M.obj) : M.mem y (M.singleton x) ↔ y = x := by
  rw [Sets.singleton,M.pair_spec,or_self]

theorem meet_one (x : M.obj) : meet M (M.singleton x) = x := by
  apply M.ext
  intro y
  rw [meet_iff ⟨x,(single x x).mpr rfl⟩]
  exact ⟨fun k => k _ ((single x x).mpr rfl),
    fun k z hz => ((single x z).mp hz).symm ▸ k⟩

theorem sub_cl (a : M.obj) : M.sub a (cl M a) := by
  intro x hx
  exact (cl_iff a x).mpr ⟨M.singleton x,fun z hz => ((single x z).mp hz).symm ▸ hx,
    ⟨x,(single x x).mpr rfl⟩,(meet_one x).symm⟩

theorem cl_mono (s : M.sub a b) : M.sub (cl M a) (cl M b) := by
  intro x hx
  obtain ⟨d,k,p,e⟩ := (cl_iff _ _).mp hx
  exact (cl_iff _ _).mpr ⟨d,subtrans k s,p,e⟩

theorem factor (h : M.mem x (cl M a)) :
    M.mem (above M a x) (parts M a) ∧ x = meet M (above M a x) := by
  obtain ⟨D,k,p,rfl⟩ := (cl_iff _ _).mp h
  have sb : M.sub D (above M a (meet M D)) := fun y hy => (above_iff _ _ _).mpr
    ⟨k y hy,fun w hw => (meet_iff p w).mp hw _ hy⟩
  have pos : Pos M (above M a (meet M D)) := p.imp fun _ => sb _
  refine ⟨(parts_iff _ _).mpr ⟨fun _ h => ((above_iff _ _ _).mp h).1,pos⟩,?_⟩
  exact subeq (fun r hr => (meet_iff pos r).mpr fun y hy => ((above_iff _ _ _).mp hy).2 r hr)
    (fun r hr => (meet_iff p r).mpr fun y hy => (meet_iff pos r).mp hr _ (sb _ hy))

/-- Flatten without choosing a presentation for each of the inner meets. -/
theorem flatten (k : M.sub D (cl M a)) (p : Pos M D) : M.mem (meet M D) (cl M a) := by
  let B := above M a (meet M D)
  have sb (d) (hd : M.mem d D) : M.sub (above M a d) B := by
    intro y hy
    obtain ⟨hy',e⟩ := (above_iff _ _ _).mp hy
    exact (above_iff _ _ _).mpr ⟨hy',fun r hr => e r ((meet_iff p r).mp hr d hd)⟩
  have pos : Pos M B := by
    obtain ⟨d,hd⟩ := p
    exact ((parts_iff _ _).mp (factor (k d hd)).1).2.imp fun _ => sb d hd _
  refine (cl_iff _ _).mpr ⟨B,fun _ h => ((above_iff _ _ _).mp h).1,pos,subeq ?_ ?_⟩
  · exact fun r hr => (meet_iff pos r).mpr fun _ h => ((above_iff _ _ _).mp h).2 r hr
  · intro r hr
    refine (meet_iff p r).mpr fun d hd => ?_
    obtain ⟨m,e⟩ := factor (k d hd)
    exact (congrArg (M.mem r) e).mpr ((meet_iff ((parts_iff _ _).mp m).2 r).mpr
      fun _ h => (meet_iff pos r).mp hr _ (sb d hd _ h))

theorem idempotent (a : M.obj) : cl M (cl M a) = cl M a := by
  refine subeq ?_ (sub_cl _)
  intro x hx
  obtain ⟨D,k,p,rfl⟩ := (cl_iff _ _).mp hx
  exact flatten k p

theorem indispensable (a : M.obj) : M.sub (basis M (cl M a)) a := by
  intro x hx
  obtain ⟨k,i⟩ := (basis_iff _ _).mp hx
  obtain ⟨D,s,p,e⟩ := (cl_iff _ _).mp k
  exact s _ (i _ (subtrans s (sub_cl _)) p e)

/-- Maximal member by the model's own finite-set induction. -/
theorem maximal (s : Small M a) (p : Pos M a) :
    ∃ x, M.mem x a ∧ ∀ y, M.mem y a → M.sub x y → M.sub y x := by
  revert p
  apply inductionSet (p:=fun b => Pos M b → ∃ x, M.mem x b ∧
    ∀ y, M.mem y b → M.sub x y → M.sub y x) (by mobj) s
  · rintro ⟨x,hx⟩; exact (M.empty_spec x hx).elim
  intro b x _ _ ih _
  by_cases u : Pos M b
  · obtain ⟨z,hz,m⟩ := ih u
    by_cases t : M.sub z x
    · refine ⟨x,memSelf b x,fun y hy k => ?_⟩
      rcases (mem_add _ _ _).mp hy with v|rfl
      · exact subtrans (m y v (subtrans t k)) t
      · exact subrefl _
    · refine ⟨z,addsub b x z hz,fun y hy k => ?_⟩
      rcases (mem_add _ _ _).mp hy with v|rfl
      · exact m y v k
      · exact (t k).elim
  · refine ⟨x,memSelf b x,fun y hy _ => ?_⟩
    rcases (mem_add _ _ _).mp hy with v|rfl
    · exact (u ⟨y,v⟩).elim
    · exact subrefl _

/-- Apply descending induction to the definable set of failures. -/
theorem generated (s : Small M c) (closed : cl M c = c) : cl M (basis M c) = c := by
  refine subeq (subtrans (cl_mono (basis_sub c)) (by rw [closed]; exact subrefl _)) ?_
  intro x hx
  by_contra no
  let B := diff M c (cl M (basis M c))
  have sub : M.sub B c := fun _ h => ((diff_iff _ _ _).mp h).1
  obtain ⟨z,hz,m⟩ := maximal (s.down sub) ⟨x,(diff_iff _ _ _).mpr ⟨hx,no⟩⟩
  obtain ⟨k,n⟩ := (diff_iff _ _ _).mp hz
  apply n
  apply sub_cl
  refine (basis_iff _ _).mpr ⟨k,fun D u p e => ?_⟩
  by_contra ne
  apply n
  have sb : M.sub D (cl M (basis M c)) := by
    intro y hy
    by_contra a
    have t : M.sub z y := fun r hr => (meet_iff p r).mp ((congrArg (M.mem r) e).mp hr) y hy
    have w := subeq t (m y ((diff_iff _ _ _).mpr ⟨u _ hy,a⟩) t)
    exact ne (w.symm ▸ hy)
  exact (congrArg (fun y => M.mem y (cl M (basis M c))) e).mpr (flatten sb p)

end IU324AD
