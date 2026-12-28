import IU13BRemaining

namespace IU13B1.Transport
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large IU13B1.Ground
open IU13B.ModelBT.Wadge.Projective
variable {M E : ZFCModel.{0}} (e : Inclusion M E) (onto : Function.Surjective e.j)
  {A B C F G H T U V X Y f g j k n m x y z a b c d i l δ κ : M.obj}
set_option maxHeartbeats 2400000


theorem equal (x y : M.obj) : e.j x = e.j y ↔ x = y := ⟨e.inj _ _,congrArg e.j⟩

theorem subset (x y : M.obj) : E.sub (e.j x) (e.j y) ↔ M.sub x y :=
  ⟨fun h _ m => (e.mem _ _).mp (h _ ((e.mem _ _).mpr m)),sub_image e⟩

theorem maps (f A B : M.obj) : E.Map (e.j f) (e.j A) (e.j B) ↔ M.Map f A B := by
  refine ⟨fun h => ?_,map_image e⟩
  have val (x) (m : M.mem x A) : M.mem (M.app f x) B ∧ M.atPair f x (M.app f x) := by
    obtain ⟨r,b⟩ := h.2 _ ((e.mem _ _).mpr m)
    obtain ⟨y,l,q⟩ := (e.members _ _).mp r
    rw [← q] at b
    have k := (e.graph _ _ _).mp b
    have eq := M.laws.application f x y k (fun z a => e.inj _ _
      ((map_at h ((e.graph _ _ _).mpr a)).symm.trans q.symm))
    rw [eq]
    exact ⟨l,k⟩
  refine ⟨?_,val⟩
  intro t m
  obtain ⟨x,i,q⟩ := h.1 _ ((e.mem _ _).mpr m)
  obtain ⟨x,l,rfl⟩ := (e.members _ _).mp i
  refine ⟨x,l,e.inj _ _ ?_⟩
  rw [q,e.ordered,map_at h ((e.graph _ _ _).mpr (val _ l).2)]

theorem inj (m : M.Map f A B) : E.InjOn (e.j f) (e.j A) ↔ M.InjOn f A := by
  refine ⟨fun h x y a b k => e.inj _ _ (h _ _ ((e.mem _ _).mpr a) ((e.mem _ _).mpr b) ?_),
    inj_image e m⟩
  rw [app_image e m a,app_image e m b,k]

theorem onto_map (m : M.Map f A B) : E.Onto (e.j f) (e.j A) (e.j B) ↔ M.Onto f A B := by
  constructor
  · intro h y k
    obtain ⟨x,a,u⟩ := h _ ((e.mem _ _).mpr k)
    obtain ⟨x,z,rfl⟩ := (e.members _ _).mp a
    rw [app_image e m z] at u
    exact ⟨x,z,e.inj _ _ u⟩
  intro h y k
  obtain ⟨y,z,rfl⟩ := (e.members _ _).mp k
  obtain ⟨x,mx,v⟩ := h _ z
  exact ⟨_,(e.mem _ _).mpr mx,(app_image e m mx).trans (congrArg _ v)⟩

theorem injection (f A B : M.obj) :
    (E.Map (e.j f) (e.j A) (e.j B) ∧ E.InjOn (e.j f) (e.j A)) ↔
    M.Map f A B ∧ M.InjOn f A := by
  rw [maps e]
  exact and_congr_right fun m => inj e m

include onto

theorem equinum (A B : M.obj) : E.Equinum (e.j A) (e.j B) ↔ M.Equinum A B := by
  unfold Sets.Equinum
  rw [onto.exists]
  refine exists_congr fun f => ?_
  rw [maps e]
  exact and_congr_right fun m => and_congr (inj e m) (onto_map e m)

theorem atMost (A B : M.obj) : E.AtMost (e.j A) (e.j B) ↔ M.AtMost A B := by
  unfold Sets.AtMost
  rw [onto.exists]
  exact exists_congr fun f => injection e f A B

theorem power (x : M.obj) : E.power (e.j x) = e.j (M.power x) := by
  apply E.laws.ext
  intro y
  obtain ⟨y,rfl⟩ := onto y
  rw [E.laws.power_spec,subset e,e.mem,M.laws.power_spec]

end IU13B1.Transport
