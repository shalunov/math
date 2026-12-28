import PanelMerge1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (B : Ground M l) {a b c t i j x y z w q d e r p f g u J F X A D S O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

variable {T U : GPanel C}

def MarkedGraph (M p : ZFSet.{u}) :=
  ∃ q ∈ M, ∃ d ∈ M, ∃ e ∈ M, ∃ r ∈ M, PartsG M p q d e r ∧
    ∃ w ∈ M, ∃ D ∈ M, ∃ S ∈ M, Part M false q w ∧ w = pair D S ∧
      (∀ i ∈ M, ∀ z ∈ M, pair i z ∈ S → z ∈ d) ∧
      ∀ i ∈ M, i ∈ D → ∀ z ∈ M, z ∈ d →
        (∃ u ∈ M, u = pair one z ∧ pair i u ∈ r) ∨ ∃ x ∈ M, HasImage M r i x z

include B in
theorem GPanel.is_marked (T : GPanel C) : MarkedGraph M T.code := by
  have h := T.form
  have u := T.view
  refine ⟨_,u.base_mem,_,u.dom,_,u.edges,_,u.entries.1,u.pieces B,_,
    B.space.pairing h.inner h.thin,_,h.inner,_,h.thin,
    ⟨_,B.space.pairing h.outer h.top,rfl⟩,rfl,fun i _ z _ => T.points i z,?_⟩
  intro i _ m z _ n
  rcases T.marked _ m _ n with f|⟨x,t⟩
  · exact .inl ⟨_,(B.unpair (B.transitive u.entries.1 f)).2,rfl,f⟩
  have w := (B.unpair (B.transitive u.entries.1 t)).2
  have g := (B.unpair w).2
  exact .inr ⟨_,(B.unpair g).1,_,w,⟨_,g,rfl,rfl⟩,t⟩

include B in
theorem to_panel (m : p ∈ C.graph.carrier) (h : MarkedGraph M p) :
    ∃ T : GPanel C, p = T.code := by
  obtain ⟨q,d,e,r,rfl,k⟩ := graph_view C m
  obtain ⟨A,R,D,S,rfl,f⟩ := sheet_form B P k.base
  obtain ⟨_,_,_,_,_,_,_,_,u,_,_,_,_,_,_,⟨_,_,l⟩,n,g,a⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := data_inj (partsG_eq u)
  obtain rfl := (pair_inj.mp l).2
  obtain ⟨rfl,rfl⟩ := pair_inj.mp n
  refine ⟨⟨_,_,_,_,_,_,_,f,k,?_,?_⟩,rfl⟩
  · intro i z t
    obtain ⟨im,zm⟩ := B.unpair (B.transitive f.thin t)
    exact g _ im _ zm t
  intro i j z t
  rcases a _ (B.transitive f.inner j) j _ (B.transitive k.dom t) t with
    ⟨_,_,rfl,b⟩|⟨x,_,_,_,⟨_,_,rfl,rfl⟩,y⟩
  · exact .inl b
  exact .inr ⟨x,y⟩

def SameBase (M p q : ZFSet.{u}) := ∃ y ∈ M, Part M true p y ∧ Part M true q y

theorem SameBase.shadow (k : SameBase M p q) (h : Shadow M p z) : Shadow M q z := by
  obtain ⟨_,t,y,b⟩ := k
  obtain ⟨_,_,c,rfl⟩ := h
  exact ⟨_,t,b,by rw [part_unique c y]⟩

def PanelFamily (C : Comparison P O H) (D : ZFSet.{u}) :=
  ∀ p ∈ D, ∃ T : GPanel C, p = T.code

include B v s in
set_option maxHeartbeats 4200000 in
theorem pick_panels (dm : D ∈ M) (sub : D ⊆ C.graph.carrier) :
    ∃ f ∈ M, IsFunc D C.graph.carrier f ∧ ∀ x y, pair x y ∈ f →
      pair y x ∈ C.graph.orderCode ∧ MarkedGraph M y ∧ SameBase M x y := by
  have z := B.transitive B.bits zero_digit
  have o := B.transitive B.bits one_digit
  have u := C.graph.order_mem
  have w := stage_size B v C
  let L := relation D C.graph.carrier (fun x y =>
    pair y x ∈ C.graph.orderCode ∧ MarkedGraph M y ∧ SameBase M x y)
  have lm : L ∈ M := B.rel dm w.1 (by
    unfold MarkedGraph SameBase HasImage Img PartsG
    simp only [Part]
    internal_def)
  obtain ⟨f,m,t,g⟩ := Ranked.pick B (((v.steps B).2.2.square B).rank w.1 w.2) dm lm (by
    intro x i
    obtain ⟨T,n,j⟩ := panel_dense B v s (sub i)
    exact ⟨_,T.valid,rel_mem.mpr ⟨i,T.valid,n,T.is_marked B,_,T.view.base_mem,j,
      ⟨_,B.space.pairing (B.space.pairing T.view.dom T.view.edges) T.view.entries.1,rfl⟩⟩⟩)
  exact ⟨_,m,t,fun _ _ h => (rel_mem.mp (g h)).2.2⟩
end IU1634.Internal
