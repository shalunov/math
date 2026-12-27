import S852Intervals
open IU16410 IU823FO IU821FO IU852FO Classical
open IU851 (UnitValue Adds BorelProb Fair C mem_cup mem_compl mem_meet mem_pre)
noncomputable section
namespace IU852FO.Sampler
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3900
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M} {f g : Γ → M.obj}
local infixl:70 " ⊗ " => prod
local infixl:65 " ⊞ " => plus
variable {X Y Z T μ coin : M.obj} {a b c d e n m k : N M}

variable {U : M.obj}

/-- Internal families of sets are represented by a single graph
whose domain is the entire model omega. -/
theorem sequence {F : N M → M.obj} (u : V (base M) (fun z => F (asN M z))) :
    ∃ t, IU851.GraphOn M M.omega t ∧ ∀ i : N M, read M t i.v = F i := by
  let T := fun z => F (asN M z)
  obtain ⟨t,e⟩ := replace M.omega ((V.root M).ord u)
  have r (z) (hz : M.mem z M.omega) : read M t z = T z :=
    IU851.graph_read (P:=fun z => M.mem z M.omega) (g:=T) e hz rfl
  refine ⟨t,fun z => (e z).trans ?_,fun n => ?_⟩
  · exact exists_congr fun z => and_congr_right fun hz => by rw [r z hz]
  · rw [r _ n.ok]; unfold T; rw [asN_v]

theorem meetV (v : V A f) (w : V A g) :
    V A (fun x => IU851.meet M (f x) (g x)) := by
  apply V.spec (r:=fun x B => ∀ z, M.mem z B ↔ M.mem z (f x) ∧ M.mem z (g x))
  · fd
  intro x B
  exact ⟨fun h => M.ext _ _ fun z => (h z).trans (mem_meet _ _ _).symm,
    by rintro rfl; exact mem_meet _ _⟩

theorem diffV (v : V A f) (w : V A g) :
    V A (fun x => IU851.compl M (f x) (g x)) := by
  apply V.spec (r:=fun x B => ∀ z, M.mem z B ↔ M.mem z (f x) ∧ ¬M.mem z (g x))
  · fd
  intro x B
  exact ⟨fun h => M.ext _ _ fun z => (h z).trans (mem_compl _ _ _).symm,
    by rintro rfl; exact mem_compl _ _⟩

theorem preV (s : M.obj) (v : V A f) : V A (fun x => IU851.pre M s (f x)) := by
  apply V.spec (r:=fun x B => ∀ z, M.mem z B ↔ M.mem z (C M) ∧ M.mem (read M s z) (f x))
  · fd
  intro x B
  exact ⟨fun h => M.ext _ _ fun z => (h z).trans (mem_pre _ _ _).symm,
    by rintro rfl; exact mem_pre _ _⟩

theorem atomV (u : Num A i) (v : RV A x) :
    V A (fun z => event (atom (i z) (Cyl (x z) (i z)))) := by
  let F := fun n : N M => atom (lo n) (hi n)
  have d : ChoiceDef M F := fun n x => atomD n.lo n.hi x
  simpa only [F,lo_cp,hi_cp] using eventD d (u.cp (cylD v u))

theorem meet_comm (U V : M.obj) : IU851.meet M U V = IU851.meet M V U := by
  apply M.ext; intro z; rw [mem_meet,mem_meet,and_comm]
theorem meet_sub (U V : M.obj) : M.sub (IU851.meet M U V) U :=
  fun _ h => ((mem_meet _ _ _).mp h).1
theorem meet_right (U V : M.obj) : M.sub (IU851.meet M U V) V :=
  fun _ h => ((mem_meet _ _ _).mp h).2

def Within (M : Model.{u}) (P : M.obj → Prop) := ∀ z, P z → M.sub z (C M)
def Basic (M : Model.{u}) (P : M.obj → Prop) :=
  ∀ (n : N M) (r : Real M), P (event (atom n (Cyl r n)))
def Difference (M : Model.{u}) (P : M.obj → Prop) :=
  ∀ U V, P U → P V → M.sub U V → P (IU851.compl M V U)
def Limit (M : Model.{u}) (P : M.obj → Prop) :=
  ∀ s U, IU851.Seq M P s → IU851.Increasing M s → IU851.Unites M s U → P U
def System (M : Model.{u}) (P : M.obj → Prop) :=
  Within M P ∧ Basic M P ∧ Difference M P ∧ Limit M P

def holdsSet (M : Model.{u}) (E : M.obj) := fun z => M.mem z E
theorem systemD (v : V A f) : D A (fun z => System M (holdsSet M (f z))) := by
  unfold System Within Basic Difference Limit holdsSet IU851.Seq IU851.GraphOn
    IU851.Increasing IU851.Unites Sets.sub
  repeat' first | with_reducible apply atomV | with_reducible apply diffV | jl1

/-- Intersection of the internal systems, expressed by a single
formula. The explicit subset test gives a domain for Separation. -/
def Gen (M : Model.{u}) (U : M.obj) :=
  M.sub U (C M) ∧ ∀ E, System M (holdsSet M E) → M.mem U E

theorem genD (v : V A f) : D A (fun a => Gen M (f a)) := by
  apply D.and
  · unfold Sets.sub; fd
  apply D.all; exact (systemD (V.last _)).imp (v.up.mem (V.last _))

theorem gen_elim {P : M.obj → Prop} (d : D (base M) P) (p : System M P)
    (h : Gen M U) : P U := by
  obtain ⟨E,e⟩ := sep (M.power (C M)) d
  have eq : holdsSet M E = P := by
    funext x
    exact propext ((e x).trans (and_iff_right_of_imp
      (fun z => (M.power_spec _ _).mpr (p.1 x z))))
  exact ((e U).mp (h.2 E (by rw [eq]; exact p))).2

theorem gen_system (M : Model.{u}) : System M (Gen M) := by
  refine ⟨fun _ h => h.1,fun n r => ?_,fun U V aa b l => ?_,fun s U t i u => ?_⟩
  · exact ⟨(atom_measurable (n:=n) ⟨r,rfl⟩).1,fun _ p => p.2.1 n r⟩
  · exact ⟨fun z h => b.1 z ((mem_compl _ _ _).mp h).1,
      fun E p => p.2.2.1 U V (aa.2 E p) (b.2 E p) l⟩
  · refine ⟨fun z e => ?_,fun E p =>
      p.2.2.2 s U ⟨t.1,fun j => (t.2 j).2 E p⟩ i u⟩
    obtain ⟨j,k⟩ := (u z).mp e
    exact (t.2 j).1 z k
end IU852FO.Sampler
