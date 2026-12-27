import IU13BGmGames
import IU13BLzFusion

/-! Separate the two closed subsets of square × Baire using only the
Borel events pulled from the square. The witness coordinate must be
available to the fusion, but unavailable to the separator. -/
namespace IU13B.ModelBT.Wadge.Sep
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {X P Y J Z A B C D R S T U V W F G K b t x y f i n m q : M.obj}

def pull (M : ZFCModel.{u}) (P Y V U : M.obj) :=
  ∀ z f, M.mem z P → M.mem f Y → (M.atPair U z f ↔ M.mem z V)

def lifted (M : ZFCModel.{u}) (X P Y b B : M.obj) :=
  ∀ U, M.mem U B ↔ M.sub U X ∧ ∃ V, M.mem V b ∧ pull M P Y V U

theorem pull_set (p : M.Product P Y X) (V : M.obj) :
    ∃ U, M.sub U X ∧ pull M P Y V U := by
  obtain ⟨U,h⟩ := M.relate P Y (M.env V) (fun s => M.mem (s 0) (s 2)) (by int16410)
  exact ⟨U,fun j hj => (p j).mpr (h.1 _ hj),h.2⟩

theorem pull_lift (p : M.Product P Y X) (h : lifted M X P Y b B) (v : M.mem V b) :
    ∃ U, M.mem U B ∧ pull M P Y V U := by
  obtain ⟨U,s,w⟩ := pull_set p V
  exact ⟨U,(h _).mpr ⟨s,V,v,w⟩,w⟩

theorem lift_sigma (p : M.Product P Y X) (s : SigmaOn M P b) :
    ∃ B, lifted M X P Y b B ∧ SigmaOn M X B := by
  obtain ⟨B,r⟩ := M.cut (M.power X) (push b (push P (M.env Y)))
    (fun a => ∃ V, M.mem V (a 1) ∧ pull M (a 2) (a 3) V (a 0))
    (by unfold pull; int16410)
  have h : lifted M X P Y b B :=
    fun U => (r _).trans (and_congr (M.laws.power_spec X U) Iff.rfl)
  have sub (U) (u : M.mem U B) := ((h U).mp u).1
  refine ⟨B,h,sub,(h _).mpr ⟨fun _ m => m,P,s.full,?_⟩,?_,?_⟩
  · intro z f hz hf
    exact ⟨fun _ => hz,fun _ => (p _).mpr ⟨z,f,hz,hf,rfl⟩⟩
  · intro U u
    obtain ⟨_,V,v,k⟩ := (h _).mp u
    obtain ⟨T,t,l⟩ := s.compl V v
    obtain ⟨W,w⟩ := difference X U
    refine ⟨W,(h _).mpr ⟨fun _ m => ((w _).mp m).1,T,t,?_⟩,w⟩
    intro z f hz hf
    have hx := (p _).mpr ⟨z,f,hz,hf,rfl⟩
    exact ⟨fun m => (l _).mpr ⟨hz,fun j => ((w _).mp m).2 ((k _ _ hz hf).mpr j)⟩,
      fun m => (w _).mpr ⟨hx,fun j => ((l _).mp m).2 ((k _ _ hz hf).mp j)⟩⟩
  · intro e he
    obtain ⟨R,k⟩ := M.relate M.omega b (push e (push P (M.env Y)))
      (fun a => ∃ U, M.atPair (a 2) (a 0) U ∧ pull M (a 3) (a 4) (a 1) U)
      (by unfold pull; int16410)
    change M.Rel M.omega b R (fun i V => ∃ U, M.atPair e i U ∧ pull M P Y V U) at k
    obtain ⟨g,hg,l⟩ := select k (fun i hi => by
      obtain ⟨_,V,v,u⟩ := (h _).mp (he.2 i hi).1
      exact ⟨V,v,_,(he.2 i hi).2,u⟩)
    have a (i) (hi : M.mem i M.omega) : pull M P Y (M.app g i) (M.app e i) := by
      obtain ⟨_,q,m⟩ := l i hi
      rw [map_at he q]
      exact m
    obtain ⟨V,v,w⟩ := s.union g hg
    obtain ⟨U,u,d⟩ := union_set he sub
    refine ⟨U,(h _).mpr ⟨u,V,v,?_⟩,d⟩
    intro z f hz hf
    exact (d _).trans ((exists_congr (fun i => and_congr_right
      (fun hi => a i hi z f hz hf))).trans (w _).symm)

def projects (M : ZFCModel.{u}) (P Y R A : M.obj) :=
  ∀ z, M.mem z A ↔ M.mem z P ∧ ∃ f, M.mem f Y ∧ M.atPair R z f

theorem transfer (u : lifted M X P Y b B) (a : projects M P Y R A)
    (d : projects M P Y S D) (h : Apart M B R S) : Apart M b A D := by
  obtain ⟨U,m,s,r⟩ := h
  obtain ⟨_,V,v,l⟩ := (u _).mp m
  refine ⟨V,v,?_,?_⟩
  · intro z hm
    obtain ⟨hz,f,hf,q⟩ := (a _).mp hm
    exact (l _ _ hz hf).mp (s _ q)
  · intro z hm j
    obtain ⟨hz,f,hf,q⟩ := (d _).mp hm
    exact r _ q ((l _ _ hz hf).mpr j)

end IU13B.ModelBT.Wadge.Sep
