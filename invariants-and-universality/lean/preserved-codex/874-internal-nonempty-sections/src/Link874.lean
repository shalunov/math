import Mass874
import IU823Strategies
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}

abbrev carrier {M : Sets.{u}} (z : ZF M) : Model.{u} :=
  ⟨M,z.ext,z.empty_spec,z.pair_spec,z.union_spec,z.power_spec,z.infinity,
   z.foundation,z.separation,z.replacement⟩

variable (z : ZF B.toSets)
include z

theorem read_at {f x y : B.obj} (e : B.atPair f x y)
    (u : ∀ y', B.atPair f x y' → y' = y) : B.app f x = y :=
  z.application _ _ _ e u

theorem on_map {f x U V : B.obj} (a : B.Map f U V) (b : B.mem x U) :
    read B f x = B.app f x :=
  pick_spec (p := B.atPair f x) (a.2 _ b).2 (fun _ g => (z.app_eq a g).symm)

theorem graph_app {f : B.obj} (h : Graph p f) (i : N B) :
    B.app f i.v = (p i).v := by
  apply read_at z ((h _).mpr ⟨i,rfl⟩)
  intro y hy
  obtain ⟨j,e⟩ := (h _).mp hy
  obtain ⟨a,b⟩ := op_inj (M:=B) e
  obtain rfl := N.ext a
  exact b

theorem graph_map {f : B.obj} (h : Graph p f) : B.Map f B.omega B.omega := by
  constructor
  · intro t ht
    obtain ⟨i,rfl⟩ := (h t).mp ht
    exact ⟨_,i.ok,by rw [graph_app z h i]⟩
  · intro j hj
    let i : N B := ⟨j,hj⟩
    change B.mem (B.app f i.v) B.omega ∧ B.atPair f i.v (B.app f i.v)
    rw [graph_app z h i]
    exact ⟨(p i).ok,(h _).mpr ⟨i,rfl⟩⟩

theorem seg_app {f : B.obj} (h : Address.Seg p n f) {i : N B} (l : i < n) :
    B.app f i.v = (p i).v := by
  apply read_at z ((h _).mpr ⟨i,l,rfl⟩)
  intro y hy
  obtain ⟨j,_,e⟩ := (h _).mp hy
  obtain ⟨a,b⟩ := op_inj (M:=B) e
  obtain rfl := N.ext a
  exact b

theorem seg_map {f : B.obj} (h : Address.Seg p n f) : B.Map f n.v B.omega := by
  constructor
  · intro t ht
    obtain ⟨i,l,rfl⟩ := (h t).mp ht
    exact ⟨_,l,by rw [seg_app z h l]⟩
  · intro j hj
    let i : N B := ⟨j,z.omega_trans _ n.ok _ hj⟩
    change B.mem (B.app f i.v) B.omega ∧ B.atPair f i.v (B.app f i.v)
    rw [seg_app z h (i:=i) hj]
    exact ⟨(p i).ok,(h _).mpr ⟨i,hj,rfl⟩⟩

#print axioms carrier
#print axioms graph_map
#print axioms seg_map
end IU874.Link
