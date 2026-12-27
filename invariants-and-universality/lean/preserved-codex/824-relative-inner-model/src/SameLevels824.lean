import SatisfactionUp824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)
universe v
variable {N : Sets.{v}} (j : Inner N M)

variable {p a X G : N.obj}
theorem closed_up (v : closed N p G) : closed M (j.i p) (j.i G) := by
  intro a X t
  obtain ⟨a,X,k,rfl,rfl⟩ := both_back j t
  obtain ⟨e,f⟩ := v _ _ k
  constructor
  · intro i m
    obtain ⟨i,mi,rfl⟩ := j.unpack m
    obtain ⟨Y,y⟩ := e i mi
    exact ⟨_,(j.at_pair ..).mpr y⟩
  · intro x
    constructor
    · intro m
      obtain ⟨x,mx,rfl⟩ := j.unpack m
      obtain ⟨i,Y,u,r,d⟩ := (f x).mp mx
      exact ⟨_,_,(j.mem ..).mpr u,(j.at_pair ..).mpr r,produced_up j d⟩
    · rintro ⟨i,Y,m,t,q⟩
      obtain ⟨i,mi,rfl⟩ := j.unpack m
      obtain ⟨Y,y,rfl⟩ := j.unpair t
      obtain ⟨x,r,rfl⟩ := produced_back j q
      exact (j.mem ..).mpr ((f x).mpr ⟨_,_,mi,y,r⟩)

theorem level_up (l : level N p a X) : level M (j.i p) (j.i a) (j.i X) := by
  obtain ⟨G,e,v⟩ := l
  exact ⟨_,closed_up j e,(j.at_pair ..).mpr v⟩

theorem level_iff (o : N.Ordinal a) :
    level M (j.i p) (j.i a) (j.i X) ↔ level N p a X := by
  refine ⟨?_,level_up j⟩
  intro m
  obtain ⟨Y,y⟩ := level_exists j.inside p a o
  obtain rfl := j.inj (level_unique j.outside _ _ (j.ordinal o) _ _ m (level_up j y))
  exact y

theorem ordinal_iff (a : N.obj) : M.Ordinal (j.i a) ↔ N.Ordinal a := by
  refine ⟨?_,j.ordinal⟩
  intro o
  have tr : ∀ b, M.isTrans (j.i b) → N.isTrans b :=
    fun _ t _ u _ v => (j.mem ..).mp (t _ ((j.mem ..).mpr u) _ ((j.mem ..).mpr v))
  exact ⟨tr _ o.1,fun _ u => tr _ (o.2.1 _ ((j.mem ..).mpr u)),
    fun x y u v => (o.2.2 _ _ ((j.mem ..).mpr u) ((j.mem ..).mpr v)).imp j.inj
      (Or.imp (j.mem ..).mp (j.mem ..).mp)⟩

variable {r : M.obj}
noncomputable def parameter (rp : real M r) : (model h r).obj :=
  (⟨r,contains_real h rp⟩ : Carrier M r)

theorem all_ordinals_old (r : M.obj) (x : M.obj) (o : M.Ordinal x) :
    ∃ i, (model h r).Ordinal i ∧ (embedding h r).i i = x := by
  obtain ⟨i,rfl⟩ := intro_obj h r (all_ordinals h r o)
  exact ⟨i,(ordinal_iff (embedding h r) i).mp o,rfl⟩

theorem parameter_real (rp : real M r) : real (model h r) (parameter h rp) :=
  ((embedding h r).real_iff _).mp rp

/-- The constructed structure itself satisfies that every set appears in
its own relativized hierarchy, for the original real as predicate. -/
theorem reconstruct (rp : real M r) (x : (model h r).obj) :
    inside (model h r) (parameter h rp) x := by
  obtain ⟨a,X,o,l,m⟩ := belongs h r x
  obtain ⟨i,t,e⟩ := all_ordinals_old h r _ o
  obtain ⟨Y,y⟩ := level_exists (inner_zf h r) (parameter h rp) i t
  have v := level_up (embedding h r) y
  rw [e] at v
  have b := level_unique h r a o X _ l v
  rw [b] at m
  exact ⟨i,Y,t,y,((embedding h r).mem ..).mp m⟩
end Brief824.Relative
