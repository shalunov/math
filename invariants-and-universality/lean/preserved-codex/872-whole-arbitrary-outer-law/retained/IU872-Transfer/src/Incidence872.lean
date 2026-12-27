import FirstHit872
import Draw872

/-!
Joint stabilization of the whole degree-incidence table. The two internal
ultrafilters in the theorem are arbitrary. Its application to a raw law H
requires that the pushforward of H to degree arrays is an ultrafilter.
H itself need not be an ultrafilter.
-/
namespace IU872.ZF.Ops
universe u
variable {V : Type u} (M : Ops V)

/-- At z = (s,d), the j-th output computes the i-th input.
L denotes the internal comparison graph on degrees. -/
def ComputesAt (L f z i j : V) :=
  ∃ d s e x y, z = M.op s d ∧ M.App f z e ∧ M.App d i x ∧ M.App e j y ∧ M.App L x y

namespace Model
variable {M} (h : M.Model) {S X U W I J D f L q a H : V}

theorem incidence_table (ad : h.AD) (u : M.Ultra S U) (w : M.Ultra X W)
    (ci : M.Countable I) (cj : M.Countable J) (L f : V) :
    ∃ K, M.Sub K (h.prod I J) ∧
      M.Mass S U (fun s => M.Mass X W (fun d =>
        ∀ i : M.El I, ∀ j : M.El J, M.App K i.val j.val ↔
          M.ComputesAt L f (M.op s.val d.val) i.val j.val)) := by
  obtain ⟨T,t,_⟩ := h.tensor_exists S X U W
  have v := h.tensor_object t u w
  obtain ⟨R,_,r⟩ := h.graph (h.prod S X) (h.prod I J)
    (fun z b => ∃ i j, b = M.op i j ∧ M.ComputesAt L f z i j)
    (by unfold ComputesAt; zf_form)
  have rt (z : M.El (h.prod S X)) (i : M.El I) (j : M.El J) :
      M.App R z.val (M.op i.val j.val) ↔ M.ComputesAt L f z.val i.val j.val := by
    rw [r]
    constructor
    · rintro ⟨_,_,i',j',e,c⟩
      obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
      exact c
    · exact fun c => ⟨z.property,h.op_mem.mpr ⟨i.property,j.property⟩,_,_,rfl,c⟩
  obtain ⟨z,m⟩ := h.stabilize_rows ad v ci cj R
  obtain ⟨K,sub,k⟩ := h.graph I J (fun i j => M.App R z.val (M.op i j)) (by zf_form)
  let P := fun p : M.El (h.prod S X) =>
    ∀ i : M.El I, ∀ j : M.El J, M.App K i.val j.val ↔ M.ComputesAt L f p.val i.val j.val
  have eq : (fun p : M.El (h.prod S X) => ∀ i : M.El I, ∀ j : M.El J,
      M.App R p.val (M.op i.val j.val) ↔ M.App R z.val (M.op i.val j.val)) = P := by
    apply funext
    intro p
    apply propext
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    have e := (k i.val j.val).trans ((and_iff_right i.property).trans (and_iff_right j.property))
    exact ⟨fun c => e.trans (c.symm.trans (rt _ _ _)),
      fun c => (rt _ _ _).trans (c.symm.trans e)⟩
  have m' : M.Mass _ T P := eq ▸ m
  obtain ⟨B,b,rp⟩ := m'
  exact ⟨K,sub,(h.tensor_mass t ⟨B,rp⟩).mp ⟨B,b,rp⟩⟩

theorem incidence_iff {s d e i j x y : V}
    (hf : M.IsFun f (h.prod S (h.space I D)) (h.space J D))
    (fe : M.App f (M.op s d) e) (dx : M.App d i x) (ey : M.App e j y) :
    M.ComputesAt L f (M.op s d) i j ↔ M.App L x y := by
  constructor
  · rintro ⟨d',s',e',x',y',p,fe',dx',ey',l⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp p
    obtain rfl := h.app_unique hf fe fe'
    obtain ⟨sd,he⟩ := h.app_mem hf fe
    obtain rfl := h.app_unique (h.space_iff.mp (h.op_mem.mp sd).2) dx dx'
    obtain rfl := h.app_unique (h.space_iff.mp he) ey ey'
    exact l
  · exact fun l => ⟨d,s,e,x,y,rfl,fe,dx,ey,l⟩

/-- Transfer along a given internal draw graph. The premise about the law
is precisely that its induced family on D^I is an internal ultrafilter. -/
theorem draw_incidence (ad : h.AD) (u : M.Ultra S U)
    (ci : M.Countable I) (cj : M.Countable J)
    {g : V} (fg : M.IsFun g (h.space I h.tape) (h.space I D))
    (pw : M.Push (h.space I h.tape) (h.space I D) H g W)
    (w : M.Ultra (h.space I D) W)
    (L f : V) :
    ∃ K, M.Sub K (h.prod I J) ∧ M.Mass S U (fun s =>
      M.Mass (h.space I h.tape) H (fun z =>
        ∀ i : M.El I, ∀ j : M.El J, M.App K i.val j.val ↔
          M.ComputesAt L f (M.op s.val (fg.eval z).val) i.val j.val)) := by
  obtain ⟨K,sub,m⟩ := h.incidence_table ad u w ci cj L f
  refine ⟨K,sub,?_⟩
  let P := fun (s : M.El S) (d : M.El (h.space I D)) =>
    ∀ i : M.El I, ∀ j : M.El J, M.App K i.val j.val ↔
      M.ComputesAt L f (M.op s.val d.val) i.val j.val
  have cp (s) : M.Internal (h.space I D) (P s) := by
    refine h.intro_test _ (fun d => ∀ i, M.E i I → ∀ j, M.E j J →
      (M.App K i j ↔ M.ComputesAt L f (M.op s.val d) i j))
      (by unfold ComputesAt; zf_form) ?_
    intro d
    exact ⟨fun e i j => e i.val i.property j.val j.property,
      fun e i hi j hj => e ⟨i,hi⟩ ⟨j,hj⟩⟩
  have eq : (fun s => M.Mass (h.space I h.tape) H (fun z => P s (fg.eval z))) =
      (fun s => M.Mass (h.space I D) W (P s)) := by
    have tw : M.Sub W (M.pow (h.space I D)) := (h.ultra_iff.mp w).1
    exact funext fun s => propext ((h.push_iff tw fg.rep).mp pw _ (cp s))
  exact eq.symm ▸ (show M.Mass S U (fun s => M.Mass (h.space I D) W (P s)) from m)

end Model
end IU872.ZF.Ops
