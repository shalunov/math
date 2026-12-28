import ExtensionRegular1636

/-! Internal relation comprehension, converse and composition. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

theorem relation (X Y : Obj U) {Q : Obj U → Obj U → Prop} (f : Name A → Name A → A)
    (hl : ∀ b, Stable (fun a => f a b)) (hr : ∀ a, Stable (f a))
    (ht : ∀ a b, Q (obj U a) (obj U b) ↔ U.holds (f a b)) :
    ∃ G, Sub G (product X Y) ∧ ∀ x y, Edge G x y ↔ x ∈ X ∧ y ∈ Y ∧ Q x y := by
  let d (z : Name A) := ⨆ a, ⨆ b, beq z (pair a b) ⊓ f a b
  let P (z : Obj U) := ∃ a b, z = opair a b ∧ Q a b
  have hd : Stable d := Stable.any fun _ => Stable.any fun _ =>
    (Stable.eq _).and (Stable.const _)
  have e (z : Name A) : P (obj U z) ↔ U.holds (d z) := by
    unfold P d
    refine ex_iff U (Stable.any fun b => (stable_pair_l b z).and (hl b)) fun a => ?_
    refine ex_iff U ((stable_pair_r a z).and (hr a)) fun b => ?_
    rw [opair_at,eq_obj,ht,both]
  obtain ⟨G,hG⟩ := separate U hd (product X Y) e
  refine ⟨G,fun z hz => ((hG z).mp hz).1,fun x y => ?_⟩
  rw [Edge,hG,pair_iff]
  constructor
  · rintro ⟨⟨hx,hy⟩,a,b,he,h⟩
    obtain ⟨rfl,rfl⟩ := (opair_eq U).mp he
    exact ⟨hx,hy,h⟩
  · exact fun h => ⟨⟨h.1,h.2.1⟩,x,y,rfl,h.2.2⟩

theorem compose {F G X Y Z : Obj U} (f : Arr F X Y) (g : Arr G Y Z) :
    ∃ H, Arr H X Z ∧ ∀ x y z, Edge F x y → Edge G y z → Edge H x z := by
  obtain ⟨a,rfl⟩ := onto U F
  obtain ⟨b,rfl⟩ := onto U G
  obtain ⟨H,hH,e⟩ := relation U X Z
    (Q := fun x z => ∃ y, Edge (obj U a) x y ∧ Edge (obj U b) y z)
    (fun x z => ⨆ y, mem (pair x y) a ⊓ mem (pair y z) b)
    (fun _ => Stable.any fun _ => (stable_edge' _ _).and (Stable.const _))
    (fun _ => Stable.any fun _ => (Stable.const _).and (stable_edge _ _))
    (fun x z => ex_iff U ((stable_edge a x).and (stable_edge' b z)) fun y => by
      rw [edge_obj,edge_obj,both])
  refine ⟨H,⟨hH,fun x hx => ?_⟩,fun _ _ _ hf hg =>
    (e ..).mpr ⟨(f.bounds hf).1,(g.bounds hg).2,_,hf,hg⟩⟩
  obtain ⟨y,hy,hf⟩ := f.value hx
  obtain ⟨z,hz,hg⟩ := g.value hy
  refine ⟨z,⟨hz,(e ..).mpr ⟨hx,hz,_,hf,hg⟩⟩,fun w hw => ?_⟩
  obtain ⟨_,_,t,ht,ht'⟩ := (e ..).mp hw.2
  rw [f.unique ht hf] at ht';exact g.unique ht' hg

theorem inverse {F X Y : Obj U} (f : Surj F X Y) (i : Inj F X Y) :
    ∃ G, Arr G Y X ∧ ∀ x y, Edge F x y ↔ Edge G y x := by
  obtain ⟨a,rfl⟩ := onto U F
  obtain ⟨G,hG,e⟩ := relation U Y X (Q := fun y x => Edge (obj U a) x y)
    (fun y x => mem (pair x y) a) (stable_edge a) (stable_edge' a)
    (fun _ _ => edge_obj U ..)
  have he (x y) : Edge (obj U a) x y ↔ Edge G y x :=
    ⟨fun h => (e ..).mpr ⟨(f.1.bounds h).2,(f.1.bounds h).1,h⟩,
      fun h => ((e ..).mp h).2.2⟩
  refine ⟨G,⟨hG,fun y hy => ?_⟩,he⟩
  obtain ⟨x,hx,h⟩ := f.2 y hy
  exact ⟨x,⟨hx,(he ..).mp h⟩,fun z hz => i.2 z hz.1 x hx y ((he ..).mpr hz.2) h⟩
end IU.Model1636.Extension
