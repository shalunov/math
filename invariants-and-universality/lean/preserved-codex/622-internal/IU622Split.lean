import IU622Prefix
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000
open IU16410
universe u
namespace IU622
variable {M : Sets.{u}} {A : Type u}

theorem compose (Z : ZF M) {f g C : M.obj} (hf : Embeds M f C) (hg : Embeds M g C) :
    ∃ h, Embeds M h C ∧ ∀ r, M.mem r C → M.app h r = M.app g (M.app f r) := by
  let s := push f (fun _ => g)
  let e : Env M (M.obj × M.obj × M.obj) := ⟨fun v => push v.2.2 (push v.2.1 (push v.1 s))⟩
  have R : V e (fun v => v.2.1) := ⟨1,fun _ => rfl⟩
  have W : V e (fun v => v.2.2) := ⟨0,fun _ => rfl⟩
  have F : V e (fun _ => f) := ⟨3,fun _ => rfl⟩
  have G : V e (fun _ => g) := ⟨4,fun _ => rfl⟩
  let p := fun r w => ∃ a, M.atPair f r a ∧ M.atPair g a w
  have d : D e (fun v => p v.2.1 v.2.2) := by
    unfold p
    apply D.ex
    exact (V.atPair Z F.up R.up (last e)).and (V.atPair Z G.up (last e) W.up)
  have eq : ∀ r w, p r w → w = M.app g (M.app f r) := by
    rintro r w ⟨a,x,y⟩
    rw [← (value Z hf.1 x).2]
    exact (value Z hg.1 y).2
  have bound : ∀ r w, p r w → M.mem r C ∧ M.mem w C := by
    intro r w h
    rw [eq _ _ h]
    obtain ⟨a,x,_⟩ := h
    have t := (value Z hf.1 x).1
    exact ⟨t,(hg.1.2 _ (hf.1.2 _ t).1).1⟩
  obtain ⟨h,hg',k⟩ := graph_of Z C C s p d bound (fun r hr =>
    ⟨_,⟨_,(hf.1.2 _ hr).2,(hg.1.2 _ (hf.1.2 _ hr).1).2⟩,eq r⟩)
  have hq := fun r hr => eq r _ (k r hr)
  refine ⟨h,⟨hg',?_,?_⟩,hq⟩
  · intro r x hr hx he
    rw [hq _ hr,hq _ hx] at he
    exact hf.2.1 r x hr hx (hg.2.1 _ _ (hf.1.2 _ hr).1 (hf.1.2 _ hx).1 he)
  · intro r hr n hn
    obtain ⟨j,hj,b⟩ := hg.2.2 _ (hf.1.2 _ hr).1 n hn
    obtain ⟨l,hl,a⟩ := hf.2.2 _ hr j hj
    refine ⟨l,hl,?_⟩
    intro x hx z
    rw [hq _ hr,hq _ hx]
    exact b _ (hf.1.2 _ hx).1 (a _ hx z)

theorem internal_image (Z : ZF M) {f C : M.obj} (hf : M.Map f C C) :
    ∃ P, Image M f C P ∧ M.sub P C := by
  let s := push C (fun _ => f)
  let e : Env M M.obj := ⟨fun y => push y s⟩
  have Y : V e id := ⟨0,fun _ => rfl⟩
  have B : V e (fun _ => C) := ⟨1,fun _ => rfl⟩
  have F : V e (fun _ => f) := ⟨2,fun _ => rfl⟩
  have d : D e (fun y => ∃ r, M.mem r C ∧ M.atPair f r y) := by
    apply D.ex
    exact ((last e).mem B.up).and (V.atPair Z F.up (last e) Y.up)
  obtain ⟨P,hP⟩ := separate Z s C _ d
  refine ⟨P,?_,fun _ h => ((hP _).mp h).1⟩
  intro y
  rw [hP]
  constructor
  · rintro ⟨_,r,hr,hy⟩
    exact ⟨r,hr,(value Z hf hy).2.symm⟩
  · rintro ⟨r,hr,rfl⟩
    exact ⟨(hf.2 _ hr).1,r,hr,(hf.2 _ hr).2⟩

/-- Split any one internal continuous copy of Cantor space by the images
of its two one-bit cylinders. Both new embedding graphs belong to M. -/
theorem split_copy (Z : ZF M) {C W : M.obj}
    (hc : ∀ r, M.mem r C ↔ M.Map r M.omega M.two) (copy : CantorCopy M C W) :
    ∃ P K, CantorCopy M C P ∧ CantorCopy M C K ∧ M.sub P C ∧ M.sub K C ∧
      M.sub P W ∧ M.sub K W ∧ ∀ y, M.mem y K → ¬ M.mem y P := by
  obtain ⟨f,hf,im⟩ := copy
  have zero : M.mem M.empty M.two :=
    (mem_succ Z _ M.one).mpr (.inl ((mem_succ Z _ _).mpr (.inr rfl)))
  have one : M.mem M.one M.two := (mem_succ Z _ _).mpr (.inr rfl)
  obtain ⟨a,ha,h0⟩ := prefix_embedding Z hc zero
  obtain ⟨b,hb,h1⟩ := prefix_embedding Z hc one
  obtain ⟨g,hg,p⟩ := compose Z ha hf
  obtain ⟨h,hh,q⟩ := compose Z hb hf
  obtain ⟨P,hP,PC⟩ := internal_image Z hg.1
  obtain ⟨K,hK,KC⟩ := internal_image Z hh.1
  refine ⟨P,K,⟨g,hg,hP⟩,⟨h,hh,hK⟩,PC,KC,?_,?_,?_⟩
  · intro y hy
    obtain ⟨r,hr,rfl⟩ := (hP y).mp hy
    exact (im _).mpr ⟨_,(ha.1.2 _ hr).1,(p _ hr).symm⟩
  · intro y hy
    obtain ⟨r,hr,rfl⟩ := (hK y).mp hy
    exact (im _).mpr ⟨_,(hb.1.2 _ hr).1,(q _ hr).symm⟩
  · intro y hy hx
    obtain ⟨r,hr,rfl⟩ := (hP y).mp hx
    obtain ⟨x,hx',e'⟩ := (hK _).mp hy
    rw [p _ hr,q _ hx'] at e'
    have eq := hf.2.1 _ _ (hb.1.2 _ hx').1 (ha.1.2 _ hr).1 e'
    have v := h1 x hx'
    rw [eq] at v
    have map := (hc _).mp (ha.1.2 _ hr).1
    exact zero_ne_succ Z M.empty ((value Z map (h0 r hr)).2.trans (value Z map v).2.symm)

end IU622
