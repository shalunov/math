import ValuationClosure1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {N H F x y : ZFSet.{u}} {P Q R : InternalForcing M} {G : Set P.Conditions}
    {J : Set R.Conditions} (Z : TransitiveZFC N)

include Z in
theorem recovers_exists (hm : H ∈ N) (xm : x ∈ N) : ∃ V ∈ N, SolvesAt N H x V := by
  induction x using WellFounded.induction
      (InvImage.wf (fun w : ZFSet.{u} => w.rank) wellFounded_lt) with
  | h x ih =>
    obtain ⟨F,fm,r,h⟩ := recovers_domain Z hm xm
    exact recovers_add Z hm xm fm r
      (fun z zm p pm a => h _ zm _ pm a (ih z (child_rank a) zm))

include Z in
theorem recovers_sound (hm : H ∈ N) (k : ∀ t, t ∈ H ↔ ∃ p ∈ G, p.val = t)
    (r : Recovers N H F) (xm : x ∈ N) (ym : y ∈ N) (q : pair x y ∈ F) :
    y = val P G x := by
  induction x using WellFounded.induction
      (InvImage.wf (fun w : ZFSet.{u} => w.rank) wellFounded_lt) generalizing y with
  | h x ih =>
    obtain ⟨s,t⟩ := r _ xm _ ym q
    apply ZFSet.ext
    intro u
    rw [mem_val]
    constructor
    · intro i
      obtain ⟨z,zm,p,_,j,a,b⟩ := s _ (Z.down ym i) i
      obtain ⟨d,g,e⟩ := (k p).mp j
      subst p
      exact ⟨z,d,a,g,ih z (child_rank a) zm (Z.down ym i) b⟩
    rintro ⟨z,p,a,g,rfl⟩
    have j := (k _).mpr ⟨p,g,rfl⟩
    have zm := Z.down (Z.unions (Z.unions xm)) (child_bound a)
    obtain ⟨w,wm,i,b⟩ := t _ zm _ (Z.down hm j) j a
    exact ih z (child_rank a) zm wm b ▸ i

include Z in
theorem extension_minimal (inc : M ⊆ N) (hm : H ∈ N)
    (k : ∀ t, t ∈ H ↔ ∃ p ∈ G, p.val = t) : extension P G ⊆ N := by
  intro z e
  obtain ⟨x,m,_,rfl⟩ := (mem_extension P G _).mp e
  obtain ⟨V,_,r,y,ym,q⟩ := recovers_exists Z hm (inc m)
  exact recovers_sound Z hm k r (inc m) ym q ▸ ym

variable (B : Ground M l) (W : TransitiveZFC M)

include B W in
theorem Above.models (h : Above P R) (j : Generic R J) :
    extension P (restrictFilter P J) ⊆ extension R J := by
  obtain ⟨H,hm,k⟩ := filter_in_extension B (h.generic B.space j)
  have s : H ⊆ P.carrier := by
    intro i hi
    obtain ⟨p,_,rfl⟩ := (k i).mp hi
    exact p.property
  exact extension_minimal (ordinary_zfc B W j) (stock_in_extension R j B.axioms.basic)
    (h.subsets B j P.carrier_mem hm s) k

include B W in
theorem IsProduct.left_models (h : IsProduct P Q R) (j : Generic R J) :
    extension P (h.left J) ⊆ extension R J := by
  rw [← h.project_eq j]
  exact h.above.models B W j


include B W in
theorem IsProduct.right_models (h : IsProduct P Q R) (j : Generic R J) :
    extension Q (h.right J) ⊆ extension R J := by
  obtain ⟨H,hm,k⟩ := filter_in_extension B j
  have inc := stock_in_extension R j B.axioms.basic
  have U := generic_space B.axioms j
  have v := two (inc P.carrier_mem) hm
  have e : ZFSet.sep (fun q => ∃ p ∈ P.carrier, pair p q ∈ H) Q.carrier ∈ extension R J :=
    coded U (inc Q.carrier_mem) v (by space_def U v; exact input.up)
  refine extension_minimal (ordinary_zfc B W j) inc e ?_
  intro q
  rw [mem_sep]
  constructor
  · rintro ⟨u,p,i,t⟩
    obtain ⟨r,m,l⟩ := (k _).mp t
    have y : r = h.pack ⟨p,i⟩ ⟨q,u⟩ := Subtype.ext l
    exact ⟨⟨q,u⟩,⟨_,y ▸ m⟩,rfl⟩
  rintro ⟨q,⟨p,t⟩,rfl⟩
  exact ⟨q.property,_,p.property,(k _).mpr ⟨_,t,rfl⟩⟩

end IU1634.Internal
