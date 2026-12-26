import IU1643Evaluation

namespace InvariantsUniversality.FixedMoving.Iteration
open Cardinal Order InvariantsUniversality.MissingColors
noncomputable section
open scoped Classical

open FOL IUActualGroundForcing IUActualGroundForcing.Membership
variable {D : Book} {M : Set V} {G : Set P} (g : Ground D M G)

def back (x c f r z : Tm) : Fm :=
  Eb x fun a => Eb c fun q => E fun w =>
    IUActualGroundForcing.Membership.both (member (pack a w) f)
      (IUActualGroundForcing.Membership.both (member (pack a q) r) (equal z (pack w q)))

def backSchema : Formula :=
  (IUActualGroundForcing.Membership.A fun s => IUActualGroundForcing.Membership.A fun x =>
    IUActualGroundForcing.Membership.A fun c => IUActualGroundForcing.Membership.A fun f =>
    IUActualGroundForcing.Membership.A fun r => separate s (back x c f r)) 0

def Back (W X C F R z : V) :=
  ∃ x ∈ X, ∃ q ∈ C, ∃ w ∈ W, ZFSet.pair x w ∈ F ∧ ZFSet.pair x q ∈ R ∧ z = ZFSet.pair w q

theorem back_separation : ∀ s ∈ world g, ∀ x ∈ world g, ∀ c ∈ world g,
    ∀ f ∈ world g, ∀ r ∈ world g, DecisionFormula.Separate (world g) s (Back (world g) x c f r) := by
  have a : ambient [] backSchema := fun s x c f r =>
    sepV s fun z => ambient [z,∅,r,f,c,x,s]
      (back (bound 1) (bound 2) (bound 3) (bound 4) (bound 6) 7)
  exact (transfer g backSchema (l := []) (by simp [elem])).mpr a

theorem realize_table {X R : V} (hx : X ∈ world g) (hr : R ∈ world g) :
    ∃ Z ∈ extensionM g, ∀ x, x ∈ Z ↔ x ∈ X ∧ ∃ p ∈ filterM g, ZFSet.pair x p.val ∈ R := by
  let J := internal g
  have B := (checked_fragment g).checkFragment J
  obtain ⟨F,hF,hc⟩ := checkGraph J B hx
  have corr := CheckFormula.correct J B.toGroundBase hc.1
  have graph := (CheckFormula.entry J corr (CheckFormula.canonical J B.toGroundBase hc)).2.2
  have hp := B.prod (B.sUnion (B.sUnion hF)) J.carrier_mem
  obtain ⟨τ,ht,e⟩ := back_separation g _ hp X hx _ J.carrier_mem _ hF R hr
  have inv (z : V) (a : z ∈ τ) : ∃ x ∈ X, ∃ p : J.Conditions,
      ZFSet.pair x p.val ∈ R ∧ z = ZFSet.pair (checkName J x) p.val := by
    obtain ⟨_,x,h,q,u,w,_,k,t,rfl⟩ := (e _ (world_down g ht a)).mp a
    exact ⟨x,h,⟨q,u⟩,t,by rw [CheckFormula.value_eq J B.toGroundBase hc.1 k]⟩
  have hn : HereditaryName J τ := by
    apply (hereditaryName_iff J _).mpr
    intro z hz
    obtain ⟨x,_,p,_,a⟩ := inv z hz
    exact ⟨_,p,a,hereditary_checkName J x⟩
  refine ⟨val J (filterM g) τ,(mem_extension _ _ _).mpr ⟨_,ht,hn,rfl⟩,fun x => ?_⟩
  rw [mem_val]
  constructor
  · rintro ⟨σ,p,a,b,w⟩
    obtain ⟨y,h,q,u,t⟩ := inv _ a
    obtain ⟨rfl,eq⟩ := ZFSet.pair_inj.mp t
    rw [val_checkName _ _ (genericM g).nonempty] at w
    subst y
    exact ⟨h,p,b,by rwa [eq]⟩
  · rintro ⟨a,p,b,c⟩
    have f := graph x a
    have k : checkName J x ∈ F.sUnion.sUnion :=
      ZFSet.mem_sUnion.mpr ⟨{x,checkName J x},ZFSet.mem_sUnion.mpr
        ⟨_,f,ZFSet.mem_pair.mpr (Or.inr rfl)⟩,ZFSet.mem_pair.mpr (Or.inr rfl)⟩
    have u := ZFSet.pair_mem_prod.mpr ⟨k,p.property⟩
    exact ⟨checkName J x,p,(e _ (world_down g hp u)).mpr
      ⟨u,x,a,_,p.property,_,(CheckFormula.entry J corr f).2.1,f,c,rfl⟩,b,
      (val_checkName _ _ (genericM g).nonempty x).symm⟩

theorem from_ground_graph {X R : V} (hx : X ∈ M) (hR : R ∈ M) :
    ∃ Z ∈ extensionM g, ∀ u ∈ M, πM M u ∈ Z ↔ u ∈ X ∧ Holds G R u := by
  obtain ⟨Z,hz,e⟩ := realize_table g (π_world g hx) (π_world g hR)
  refine ⟨Z,hz,fun u hu => ?_⟩
  rw [e,π_mem g hu]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨p,hp,w⟩
    obtain ⟨q,hq,rfl⟩ := represent p
    refine ⟨q,(filter_iff g hq).mp hp,?_⟩
    apply (π_mem g (pair_in g hu hq) R).mp
    rw [π_pair g hu hq]
    exact w
  · rintro ⟨p,hp,w⟩
    have h := g.generic.sub hp
    refine ⟨_,(filter_iff g h).mpr hp,?_⟩
    have r := (π_mem g (pair_in g hu h) R).mpr w
    rw [π_pair g hu h] at r
    exact r

end
end InvariantsUniversality.FixedMoving.Iteration
