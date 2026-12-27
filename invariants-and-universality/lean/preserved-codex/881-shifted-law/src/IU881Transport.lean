import IU881Branch
/-! Coupling arbitrary events by an internal partial bijection of tape
positions. The matching can use any subset of the two tapes. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v : M.obj} {k n m l : N M}


def related (R : M.obj) (x y : Real M) :=
  ∀ i j, edge R i j → (M.mem i.v x.v ↔ M.mem j.v y.v)

theorem front_exists (no : ¬ ∃ n, hit M (projected M R O) Y n) (n : N M) :
    ∃ w, front R O Y n w := by
  have h : ¬ ∀ u, M.sub u n.v → fit R u (pre n Y) n → seen M O u n :=
    fun p => no ⟨n,_,(projected_mem R O (pre_ext n Y).1).mpr p,pre_ext n Y⟩
  obtain ⟨w,t⟩ := Classical.not_forall.mp h
  obtain ⟨a,t⟩ := Classical.not_imp.mp t
  obtain ⟨b,t⟩ := Classical.not_imp.mp t
  exact ⟨w,a,fun i j hi hj e => (b i j hi hj e).trans (pre_same n Y j hj),t⟩

theorem path_witness (y : Real M) (no : ¬ ∃ n, hit M (projected M R O) y.v n) :
    ∃ x : Real M, related R x y ∧ ¬ ∃ n, hit M O x.v n := by
  let x : Real M := ⟨path M R O y.v,fun t ht => ((path_mem M R O y.v t).mp ht).1⟩
  have a (n) : alive R O y.v n x.v := path_live (front_exists no) n
  refine ⟨x,fun i j e => ?_,?_⟩
  · let n := S (plus i j)
    obtain ⟨l,le,w,f,s⟩ := a n n
    have hi : i < n := ltS.mpr (leP i j)
    have hj : j < n := ltS.mpr (leQ i j)
    exact (s i hi).symm.trans (f.2.1 i j (tll hi le) (tll hj le) e)
  · rintro ⟨n,t⟩
    obtain ⟨l,le,w,f,s⟩ := a n n
    exact f.2.2 ⟨f.1,n,le,s.rev.carry t⟩

variable {p q : Real M → Prop}

theorem transport (r : partialBij M R) (u : ∀ x y, related R x y → p x → q y)
    (a : Fair M p) : Fair M q := by
  intro k
  obtain ⟨O,h,b⟩ := a k
  refine ⟨projected M R O,projected_budget r h,fun y hy => ?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨x,e,t⟩ := path_witness y no
  exact t (b _ (fun v => hy (u _ _ e v)))

def flipEdges (M : Model.{u}) (R : M.obj) :=
  cut M (cross M M.omega M.omega) fun t =>
    ∃ i j : N M, t = M.ordered j.v i.v ∧ edge R i j

theorem flip_edge (R : M.obj) (i j : N M) :
    edge (flipEdges M R) j i ↔ edge R i j := by
  unfold flipEdges edge
  rw [mem_cut _ (by sets881)]
  constructor
  · rintro ⟨_,a,b,e,h⟩
    obtain ⟨u,v⟩ := op_inj (M:=M) e
    rwa [u,v]
  · exact fun h => ⟨in_cross j.ok i.ok,i,j,rfl,h⟩

theorem fair_transport (r : partialBij M R)
    (u : ∀ x y, related R x y → (p x ↔ q y)) : Fair M p ↔ Fair M q := by
  have rev : partialBij M (flipEdges M R) :=
    ⟨fun _ _ _ a b => r.2 _ _ _ ((flip_edge _ _ _).mp a) ((flip_edge _ _ _).mp b),
     fun _ _ _ a b => r.1 _ _ _ ((flip_edge _ _ _).mp a) ((flip_edge _ _ _).mp b)⟩
  exact ⟨transport r (fun x y e => (u x y e).mp),
    transport rev (fun y x e => (u x y (fun i j h => (e j i ((flip_edge R i j).mpr h)).symm)).mpr)⟩

end IU881.Shift
