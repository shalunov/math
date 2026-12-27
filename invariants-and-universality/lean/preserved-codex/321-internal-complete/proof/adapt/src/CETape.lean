import CECollapse
import IU311Coding
open IU16410 IU823FO Classical
noncomputable section
namespace CE321.Bridge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

variable {t e : M.obj}
theorem on_iff (a t : M.obj) : IU311Internal.On M a t ↔ t = graph M a (read M t) := by
  have E (z) := mem_img (M:=M) a (f:=fun i => M.ordered i (read M t i)) (by ob) z
  constructor
  · intro h; exact M.ext _ _ fun z => (h z).trans (E z).symm
  intro h z
  exact (iff_of_eq (congrArg (M.mem z) h)).trans (E z)

theorem on_graph (a : M.obj) {p : M.obj → M.obj} (d : V (base M) p) :
    IU311Internal.On M a (graph M a p) := (on_iff _ _).mpr (graph_canon a d)

theorem pad (t : M.obj) : IU311Internal.Pad M t ↔ Tape M t := by
  rw [IU311Internal.Pad,Tape,on_iff]
  apply and_congr_right; intro _
  constructor
  · intro h i
    exact ((IU311Internal.letter_iff M _).mp (h _ i.ok)).imp_left (M.power_spec _ _).mp
  intro h i hi
  exact (IU311Internal.letter_iff M _).mpr ((h ⟨i,hi⟩).imp_left (M.power_spec _ _).mpr)

theorem range_iff (t a : M.obj) : IU311Internal.Ranges M t a ↔
    ∀ z, M.mem z a ↔ M.sub z M.omega ∧ ∃ i : N M, read M t i.v = z := by
  unfold IU311Internal.Ranges IU311Internal.Cantor
  simp only [M.power_spec]

theorem listed (a : M.obj) : IU311Internal.Xh M a ↔ Listed M a := by
  constructor
  · rintro ⟨p,h,k⟩; exact names_listed ⟨(pad p).mp h,(range_iff _ _).mp k⟩
  intro h; obtain ⟨p,h,k⟩ := name_exists h
  exact ⟨p,(pad p).mpr h,(range_iff _ _).mpr k⟩

theorem vector (a t : M.obj) : IU311Internal.Vector M a t ↔ Tuple M a t := by
  simp only [IU311Internal.Vector,Tuple,on_iff,listed]

theorem act_eq (e a t : M.obj) : IU311Internal.act M e a t = liftTuple M e a t := by
  obtain ⟨h,u⟩ := IU311Internal.act_spec (M:=M) e a t
  apply h.ext (on_graph a (by pf))
  intro i hi
  exact (u i hi).trans (read_graph (p:=fun j => read M e (read M t j)) (by pf) hi).symm

theorem output (h : IU311Internal.X M a) : Listed M a ∧ Endless M a := by
  obtain ⟨p,g,_,inj,u⟩ := h
  exact ⟨(listed _).mp p,g,fun i => u _ i.ok,fun i j e => N.ext (inj _ _ i.ok j.ok e)⟩

theorem transfer_names (h : IU311Internal.BorelLift M e b) (n : Names M t a) :
    Names M (read M b t) (read M e a) := by
  have eq := M.ext a _ fun x => (((range_iff _ _).mpr n.2) x).trans (IU311Internal.ranges_spec M t x).symm
  rw [eq]
  obtain ⟨p,q⟩ := h.2.1 t ((pad t).mpr n.1)
  exact ⟨(pad _).mp p,(range_iff _ _).mp q⟩

theorem small_iff (a : M.obj) : IU311Internal.Small M a ↔ Small M a := by
  constructor
  · intro h; apply h.induct (P:=Small M) (by fiobj) (small_empty _)
    exact fun _ _ s x _ _ => s.more x
  intro h
  apply inductionSet (p:=IU311Internal.Small M) (IU311Internal.dSmall (V.root _)) h
    (IU311Internal.small_empty _)
  exact fun _ x _ _ s => s.add x

end CE321.Bridge
