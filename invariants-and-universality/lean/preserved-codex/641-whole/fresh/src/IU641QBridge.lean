import IU641Residual
import IU632Compose

/-! Extensional transport between the membership-language graph presentations.
No choice of representatives, real coding change, or standardness assumption. -/
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

open InvariantsUniversality.Chapter6

theorem sameQ (M : Model.{u}) : InternalJ.quot M = Q M := by
  have same (x : Real M) : InternalJ.cls x = cls M x.v := by
    apply M.ext
    intro y
    rw [InternalJ.mem_cls, cls_spec]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨n,h,e⟩
      exact ⟨⟨n,h⟩,fun i hi => e _ i.ok (nlt hi)⟩
    · rintro ⟨n,e⟩
      exact ⟨n.v,n.ok,fun i hi h => e ⟨i,hi⟩ ((split_lt ⟨i,hi⟩ n).resolve_left h)⟩
  apply M.ext
  intro a
  rw [InternalJ.mem_quot,Q_spec]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.v,real_mem x,same x⟩
  · rintro ⟨x,h,rfl⟩
    let y : Real M := ⟨x,(M.power_spec _ _).mp h⟩
    exact ⟨y,(same y).symm⟩

theorem sameThree (M : Model.{u}) (X T : M.obj) :
    InternalJ.triple M.mem X T ↔ Three M X T := by
  constructor
  · rintro ⟨s,a,b,c,ab,ac,bc,p⟩
    exact ⟨a,b,c,s _ ((p _).mpr (.inl rfl)),s _ ((p _).mpr (.inr (.inl rfl))),
      s _ ((p _).mpr (.inr (.inr rfl))),ab,ac,bc,
      M.ext _ _ fun z => (p z).trans (triple_mem M a b c z).symm⟩
  · intro h
    refine ⟨h.sub,?_⟩
    obtain ⟨a,b,c,_,_,_,ab,ac,bc,rfl⟩ := h
    exact ⟨a,b,c,ab,ac,bc,triple_mem M a b c⟩

theorem fullToJ {B X : M.obj} (h : Full M X B) : InternalJ.full M.mem B X := by
  obtain ⟨sub,F,hF⟩ := h
  refine ⟨sub,F,⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨x,y,rfl,hx,hy⟩ := hF.1 _ hp
    exact ⟨_,_,hx,hy,(InternalJ.op_iff M _ _ _).mpr rfl⟩
  · intro x hx
    obtain ⟨y,a,u⟩ := hF.2.1 x hx
    obtain ⟨i,j,e,_,hj⟩ := hF.1 _ a
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) e
    exact ⟨y,⟨hj,(InternalJ.app_iff M _ _ _).mpr a⟩,
      fun z hz => u z ((InternalJ.app_iff M _ _ _).mp hz.2)⟩
  · intro y hy
    obtain ⟨x,a,u⟩ := hF.2.2 y hy
    obtain ⟨i,j,e,hi,_⟩ := hF.1 _ a
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) e
    exact ⟨x,⟨hi,(InternalJ.app_iff M _ _ _).mpr a⟩,
      fun z hz => u z ((InternalJ.app_iff M _ _ _).mp hz.2)⟩

/-- The very graph supplied by the donor, including its full domain,
is a fixed unordered witness in the receiving presentation. -/
theorem transportJ {X : M.obj}
    (h : InternalJ.hits M.mem X (fun b => M.mem b X)) :
    ∃ J, FixedJ M X J := by
  obtain ⟨J,g,c⟩ := h
  have ht (t) := (triples_spec M X t).trans (sameThree M X t).symm
  refine ⟨J,⟨?_,?_⟩,?_⟩
  · intro p
    constructor
    · intro hp
      obtain ⟨t,b,a,_,op⟩ := g.1 _ hp
      obtain rfl := (InternalJ.op_iff M _ _ _).mp op
      have e := InternalJ.read_spec g ((InternalJ.app_iff M _ _ _).mpr hp)
      exact ⟨t,(ht _).mpr a, by rw [e]⟩
    · rintro ⟨t,a,rfl⟩
      obtain ⟨b,⟨_,ap⟩,_⟩ := g.2 _ ((ht _).mp a)
      rw [InternalJ.read_spec g ap]
      exact (InternalJ.app_iff M _ _ _).mp ap
  · intro t a
    obtain ⟨b,⟨hb,ap⟩,_⟩ := g.2 _ ((ht _).mp a)
    rw [InternalJ.read_spec g ap]
    exact hb
  · intro B hB b hb
    obtain ⟨t,a,ap⟩ := c B (fullToJ hB) b hb
    exact ⟨t,(sameThree M _ _).mp a,InternalJ.read_spec g ap⟩

end IU641.FO
