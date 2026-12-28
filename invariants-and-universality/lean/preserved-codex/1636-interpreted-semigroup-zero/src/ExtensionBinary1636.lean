import ExtensionGraph1636

/-! A single Fσ relation on internal Cantor space. Every binary
table on an internally embeddable set receives separate internal labels. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

theorem projection_rel (D i : Obj U) :
    ∃ B, Sub B (sq U) ∧ ∀ z ∈ sq U, z ∈ B ↔ ∃ t, Edge D z t ∧ i ∈ t := by
  obtain ⟨d,rfl⟩ := onto U D
  obtain ⟨a,rfl⟩ := onto U i
  let f (z : Name A) := ⨆ t, mem (pair z t) d ⊓ mem a t
  have h : Stable f := Stable.any fun _ => (stable_edge' d _).and (Stable.const _)
  obtain ⟨B,hB⟩ := separate U h (sq U)
    (Q := fun z => ∃ t, Edge (obj U d) z t ∧ obj U a ∈ t)
    (fun z => ex_iff U ((stable_edge d z).and (Stable.has a)) fun t => by
      rw [edge_obj,mem_obj,both])
  exact ⟨B,fun z hz => ((hB z).mp hz).1,fun z hz => by rw [hB,and_iff_right hz]⟩

theorem characteristic (T : Obj U) (i : Obj U) (hi : i ∈ naturals U) :
    ∃ G, Arr G (sq U) (reals U) ∧ ∀ z y, Edge G z y → (z ∈ T ↔ i ∈ y) := by
  obtain ⟨t,rfl⟩ := onto U T
  obtain ⟨a,ha⟩ := onto U (naturals U)
  obtain ⟨G,hG,e⟩ := relation U (sq U) (reals U)
    (Q := fun z y => (z ∈ obj U t → y = naturals U) ∧ (z ∉ obj U t → y = null U))
    (fun z y => (mem z t ⇨ beq y a) ⊓ ((mem z t)ᶜ ⇨ beq y empty))
    (fun _ => ((Stable.inside t).imp (Stable.const _)).and
      ((Stable.inside t).not.imp (Stable.const _)))
    (fun _ => ((Stable.const _).imp (Stable.eq _)).and ((Stable.const _).imp (Stable.eq _)))
    (fun z y => by rw [both,implies,implies,U.neg,← ha,null,mem_obj,eq_obj,eq_obj])
  have n : naturals U ∈ reals U := (mem_power U ..).mpr fun _ h => h
  have m : null U ∈ reals U := (mem_power U ..).mpr fun x h => (not_null U x h).elim
  refine ⟨G,⟨hG,fun z hz => ?_⟩,fun z y h => ?_⟩
  · by_cases h : z ∈ obj U t
    · exact ⟨_,⟨n,(e ..).mpr ⟨hz,n,fun _ => rfl,fun hn => (hn h).elim⟩⟩,
        fun _ hw => ((e ..).mp hw.2).2.2.1 h⟩
    · exact ⟨_,⟨m,(e ..).mpr ⟨hz,m,fun hp => (h hp).elim,fun _ => rfl⟩⟩,
        fun _ hw => ((e ..).mp hw.2).2.2.2 h⟩
  · obtain ⟨_,_,f,g⟩ := (e ..).mp h
    exact ⟨fun h => (f h).symm ▸ hi,fun h => by_contra fun hn =>
      not_null U i ((g hn) ▸ h)⟩

theorem push_table {K J : Obj U} (hj : Inj J K (reals U)) (T : Obj U) :
    ∃ P, Sub P (sq U) ∧ ∀ x y a b, Edge J x a → Edge J y b → (Edge T x y ↔ Edge P a b) := by
  obtain ⟨j,rfl⟩ := onto U J
  obtain ⟨t,rfl⟩ := onto U T
  obtain ⟨P,hP,e⟩ := relation U (reals U) (reals U)
    (Q := fun a b => ∃ x y, Edge (obj U j) x a ∧ Edge (obj U j) y b ∧ Edge (obj U t) x y)
    (fun a b => ⨆ x, ⨆ y, mem (pair x a) j ⊓ (mem (pair y b) j ⊓ mem (pair x y) t))
    (fun _ => Stable.any fun _ => Stable.any fun _ => (stable_edge _ _).and (Stable.const _))
    (fun _ => Stable.any fun _ => Stable.any fun _ =>
      (Stable.const _).and ((stable_edge _ _).and (Stable.const _)))
    (fun a b => ex_iff U (Stable.any fun y => (stable_edge' j a).and
      ((Stable.const _).and (stable_edge' t y))) fun x => ex_iff U
        ((Stable.const _).and ((stable_edge' j b).and (stable_edge t x))) fun y => by
          rw [both,both,edge_obj,edge_obj,edge_obj])
  refine ⟨P,hP,fun x y a b hx hy => ⟨fun h => (e ..).mpr
    ⟨(hj.1.bounds hx).2,(hj.1.bounds hy).2,_,_,hx,hy,h⟩,fun h => ?_⟩⟩
  obtain ⟨_,_,v,w,hv,hw,hvw⟩ := (e ..).mp h
  rw [hj.2 x (hj.1.bounds hx).1 v (hj.1.bounds hv).1 _ hx hv,
    hj.2 y (hj.1.bounds hy).1 w (hj.1.bounds hw).1 _ hy hw]
  exact hvw
end IU.Model1636.Extension
