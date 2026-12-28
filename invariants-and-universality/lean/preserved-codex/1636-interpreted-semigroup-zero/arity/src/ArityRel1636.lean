import ArityCatalog1636

/-! Comprehension of internal relations and the graph induced by a
pointwise injection on an arbitrary internal power. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}
    {I K D J Y Z : Obj U}

theorem Local.relation {Q : ∀ V : Ultra A, Obj V → Obj V → Prop}
    (hl : ∀ x y, Local (fun V => Q V (obj V x) (obj V y))) (U : Ultra A) (X Y : Obj U) :
    ∃ G, Sub G (product X Y) ∧ ∀ x y, Edge G x y ↔ x ∈ X ∧ y ∈ Y ∧ Q U x y := by
  obtain ⟨D,hD⟩ := onto U (product X Y)
  let S (V : Ultra A) (z : Obj V) := ∃ x y, z = opair x y ∧ Q V x y
  have l (z : Name A) : Local (fun V => S V (obj V z)) := by
    unfold S
    open SectionName in
      exact Local.ex fun x => Local.ex fun y => ((raw z).equal ((raw x).ordered (raw y))).and
        (hl x y)
  obtain ⟨G,hG⟩ := Local.cut (S := S) l D
  refine ⟨obj U G,fun z hz => hD ▸ ((hG U _).mp hz).1,fun x y => ?_⟩
  rw [Edge,hG,hD,pair_iff]
  constructor
  · rintro ⟨⟨hx,hy⟩,a,b,e,h⟩
    obtain ⟨rfl,rfl⟩ := (opair_eq U).mp e
    exact ⟨hx,hy,h⟩
  · exact fun h => ⟨⟨h.1,h.2.1⟩,x,y,rfl,h.2.2⟩

def Along {U : Ultra A} (J t w : Obj U) :=
  ∀ i a b, Edge t i a → Edge J a b → Edge w i b

theorem SectionName.along {J t w : ∀ V : Ultra A, Obj V} (j : SectionName J)
    (a : SectionName t) (b : SectionName w) :
    Local (fun V => Along (J V) (t V) (w V)) := by
  unfold Along
  exact Local.all fun i => Local.all fun x => Local.all fun y =>
    (a.edge (raw i) (raw x)).imp ((j.edge (raw x) (raw y)).imp
      (b.edge (raw i) (raw y)))

theorem lift_injection (h : Inj J K D) (y : FunctionSet Y I K) (z : FunctionSet Z I D) :
    ∃ H, Inj H Y Z ∧ ∀ t w, Edge H t w → Along J t w := by
  obtain ⟨j,rfl⟩ := onto U J
  obtain ⟨H,s,e⟩ := Local.relation (Q := fun V t w => Along (obj V j) t w)
    (fun a b => (SectionName.raw j).along (.raw a) (.raw b)) U Y Z
  refine ⟨H,⟨⟨s,?_⟩,?_⟩,fun _ _ k => ((e ..).mp k).2.2⟩
  · intro t ht
    have f := (y t).mp ht
    obtain ⟨w,hw,k⟩ := compose U f h.1
    have m := (z _).mpr hw
    refine ⟨w,⟨m,(e ..).mpr ⟨ht,m,k⟩⟩,?_⟩
    rintro b ⟨hb,eb⟩
    have a := (z b).mp hb
    refine Arr.ext a hw fun d hd => ?_
    obtain ⟨i,hi,u,_,rfl⟩ := (prod_iff U ..).mp (a.1 _ hd)
    obtain ⟨x,hx,ex⟩ := f.value hi
    obtain ⟨v,_,ev⟩ := h.1.value hx
    rw [a.unique (y := u) hd (((e ..).mp eb).2.2 i x v ex ev)]
    exact k _ _ _ ex ev
  · intro a ha b hb w ea eb
    have f := (y _).mp ha
    have g := (y _).mp hb
    have hw := (z _).mp ((e ..).mp ea).2.1
    refine Arr.ext f g fun d hd => ?_
    obtain ⟨i,hi,x,hx,rfl⟩ := (prod_iff U ..).mp (f.1 _ hd)
    obtain ⟨u,hu,eu⟩ := g.value hi
    obtain ⟨v,_,ev⟩ := h.1.value hx
    obtain ⟨l,_,el⟩ := h.1.value hu
    have eq := hw.unique (((e ..).mp ea).2.2 i x v hd ev) (((e ..).mp eb).2.2 i u l eu el)
    subst l
    rw [h.2 x hx u hu v ev el]
    exact eu
end IU.Model1636.Extension
