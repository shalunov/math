import MartinLR.Statement

/-! Real-valued maps given in the model are a special case. No choice of
a real-valued lift for a map on degrees is asserted or used. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal (Cofinal AboveJump)
noncomputable section
namespace MartinLR
universe u
variable {M : Model.{u}} {f : Real M → Real M} {H : Real M → Real M → Prop}
set_option maxHeartbeats 2000000

theorem lift_map (g : Field (fun x => (f x).v))
    (i : ∀ x y, degree x = degree y → degree (f x) = degree (f y)) :
    DegreeMap (M:=M) (fun x => degree (f x)) := by
  refine ⟨?_,fun x => ⟨_,rfl⟩,i⟩
  let v := RV.view (V.root M)
  have w : RV (base M) (fun z => f (view M z)) := g.graph v
  obtain ⟨G,h⟩ := replace (M.power M.omega) ((V.root M).ord (V.degree w))
  refine ⟨G,fun z => (h _).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,l,rfl⟩
    let x : Real M := ⟨a,(M.power_spec _ _).mp l⟩
    exact ⟨x,by change M.ordered x.v (degree (f (view M x.v))) = _; rw [view_eq]⟩
  rintro ⟨x,rfl⟩
  exact ⟨x.v,(M.power_spec _ _).mpr x.sub,by rw [view_eq]⟩

theorem lift_strict : OnCone (Raises (M:=M) (fun x => degree (f x))) ↔
    OnCone (fun x => TLe x (f x) ∧ ¬TLe (f x) x) := by
  constructor
  · intro h
    apply cone_map h
    rintro x ⟨y,e,l,n⟩
    obtain ⟨_,v⟩ := (degree_eq _ _).mp e
    exact ⟨l.trans v,fun p => n (v.trans p)⟩
  exact fun p => cone_map p fun x h => ⟨f x,rfl,h⟩

theorem lift_bound : Cofinal (BoundedAt H (fun x => degree (f x))) ↔
    (∀ b, ∃ x, TLe b x ∧ ∃ B, H x B ∧ ∀ z, MartinLof B z → MartinLof (f x) z) := by
  constructor
  · intro h
    apply often_map h
    rintro x ⟨y,B,e,k,l⟩
    exact ⟨B,k,l.lower ((degree_eq _ _).mp e).1⟩
  intro h
  apply often_map h
  rintro x ⟨B,k,l⟩
  exact ⟨f x,B,rfl,k,l⟩

theorem lift_jump : OnCone (AboveJump (M:=M) (fun x => degree (f x))) ↔
    OnCone (fun x => TLe (jump x) (f x)) := by
  constructor
  · intro h
    apply cone_map h
    rintro x ⟨y,e,l⟩
    exact l.trans ((degree_eq _ _).mp e).2
  exact fun h => cone_map h fun x t => ⟨f x,rfl,t⟩

end MartinLR
