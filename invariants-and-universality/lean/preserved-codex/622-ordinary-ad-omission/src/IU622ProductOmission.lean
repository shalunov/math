import IU622MovingBound
open IU16410 IU823FO Classical IU622F
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622Join
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

open IU311Internal
variable {mode : IU622.Mode}

/-- Literal moving-tag condition (v). No choice function is part of this
hypothesis. The set coding the product is quantified internally. -/
def Moving (L : IU622.Data (native M) mode) :=
  ∃ U, ProductSet M L.κ L.C U ∧ (native M).AtMost L.D U

theorem moving_at {L : IU622.Data (native M) mode} {U : M.obj}
    (p : ProductSet M L.κ L.C U) (v : Moving L) : (native M).AtMost L.D U := by
  obtain ⟨V,q,h⟩ := v
  have e := M.ext V U (fun z => (q z).trans (p z).symm)
  subst V
  exact h

theorem upper_of_full {A' D₀ U f : M.obj} (l : TagMap M f A' U)
    (e : (native M).Equinum A' D₀) : (native M).AtMost D₀ U := by
  obtain ⟨_,m,i,o⟩ := e
  obtain ⟨g,a,b,_⟩ := inverse_equiv m i o
  obtain ⟨h,on,t⟩ := map_exists D₀ (f:=fun x => read M f (read M g x)) (by fo)
  refine ⟨h,⟨fun _ k => (on _).mp k,?_⟩,?_⟩
  · intro x hx
    refine ⟨?_,(on _).mpr ⟨_,hx,rfl⟩⟩
    change M.mem (read M h x) U
    rw [t x hx]
    exact (l.1.2 _ (a.2 _ hx).1).1
  · intro x y hx hy eq
    exact b x y hx hy (l.2.1 _ _ (a.2 _ hx).1 (a.2 _ hy).1
      ((t _ hx).symm.trans (eq.trans (t _ hy))))

theorem full_iff_moving (L : IU622.Data (native M) mode) {P A' U : M.obj}
    (p : ProductSet M L.κ L.C U) (s : M.sub P L.C)
    (r : IU622.Restriction (native M) L.E L.C L.κ P A') (l : Labelled L P A' U) :
    (native M).Equinum A' L.D ↔ Moving L := by
  obtain ⟨_,_,_,_,f,_⟩ := l
  exact ⟨fun e => ⟨U,p,upper_of_full f e⟩,
    fun v => absorb (restriction_sub L s r) f (moving_at p v)⟩

/-- Pointwise input to the original product-cancellation theorem. Only
the ambient domain's graph remains to be supplied in this direction. -/
theorem cancel_selected {L : IU622.Data (native M) mode} {P K A' B U : M.obj}
    (p : ProductSet M L.κ L.C U) (a : Labelled L P A' U) (b : Labelled L K B U)
    (d : ToProduct M L.κ L.C L.D) :
    (native M).Equinum A' L.D ∧ (L.κ ≠ M.empty → (native M).Equinum B L.D) :=
  cardinal_transfer L d (has_product p a) (fun _ => has_product p b)

/-- The exact ordinary-AD conclusion and a characterization of when the
very same two restrictions preserve cardinality. -/
theorem joint_product_omission (H : IU622.Data (native M) .hc)
    (L : IU622.Data (native M) .tagged) (rows : L.κ = H.κ) (rels : L.E = H.E)
    (ad : AD M) :
    ∃ P K A' B U, Both H L P K A' B U ∧ L.D = H.D ∧
      ToProduct M H.κ H.C A' ∧ ToProduct M H.κ H.C B ∧
      ((native M).Equinum A' H.D ↔ Moving H) ∧
      ((native M).Equinum B H.D ↔ Moving H) := by
  obtain ⟨P,K,A',B,U,s⟩ := labelled_omission H L rows rels ad
  have h := s.2.2.1
  have p := s.2.2.2.2.1
  have a := s.2.2.2.2.2.1
  have b := s.2.2.2.2.2.2.1
  have same : L.C = H.C := M.ext _ _ (fun x => (L.cantor x).trans (H.cantor x).symm)
  have t := L.tagged
  rw [rows,rels,same] at t
  have d := M.ext L.D H.D (fun z => (t z).trans (H.tagged z).symm)
  exact ⟨P,K,A',B,U,s,d,has_product p a,has_product p b,
    full_iff_moving H p h.2.2.1 h.2.2.2.2.2.1 a,
    full_iff_moving H p h.2.2.2.1 h.2.2.2.2.2.2.1 b⟩

def emptyFamily (L : IU622.Data (native M) mode) (v : IU622.Mode) :
    IU622.Data (native M) v where
  C := L.C
  κ := L.κ
  E := L.E
  D := L.D
  δ := M.empty
  F := M.empty
  dom := L.dom
  cod := M.empty
  rowSpace := L.rowSpace
  maps := M.empty
  cantor := L.cantor
  rows := L.rows
  relations := L.relations
  equivalences := L.equivalences
  small := L.small
  tagged := L.tagged
  index := ⟨fun _ h => (M.empty_spec _ h).elim,fun _ h => (M.empty_spec _ h).elim,
    fun _ _ h => (M.empty_spec _ h).elim⟩
  finite := L.finite
  family := IU622.empty_map (zf M) _
  functions := fun _ h => (M.empty_spec _ h).elim
  outputs := fun _ h => (M.empty_spec _ h).elim

theorem qomit_moving (L : IU622.Data (native M) mode) (ad : AD M) :
    ∃ P K A' B, Perfect M L.C P ∧ Perfect M L.C K ∧ Omission L P K A' B ∧
      ToProduct M L.κ L.C A' ∧ ToProduct M L.κ L.C B ∧
      (Moving L → (native M).Equinum A' L.D ∧ (L.κ ≠ M.empty → (native M).Equinum B L.D)) := by
  cases mode
  · obtain ⟨P,K,A',B,_,⟨p,k,h,_⟩,_,a,b,v,w⟩ :=
      joint_product_omission L (emptyFamily L .tagged) rfl rfl ad
    exact ⟨P,K,A',B,p,k,h,a,b,fun m => ⟨v.mpr m,fun _ => w.mpr m⟩⟩
  · obtain ⟨P,K,A',B,_,⟨p,k,_,h,_⟩,_,a,b,v,w⟩ :=
      joint_product_omission (emptyFamily L .hc) L rfl rfl ad
    exact ⟨P,K,A',B,p,k,h,a,b,fun m => ⟨v.mpr m,fun _ => w.mpr m⟩⟩

end IU622Join
