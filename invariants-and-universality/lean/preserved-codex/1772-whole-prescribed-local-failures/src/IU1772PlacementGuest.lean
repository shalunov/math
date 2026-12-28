import IU1772PlacementRead
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Placement
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem read_pair (W : Space M) (B : GroundZF M) (P Q : InternalForcing M)
    (ht : t ∈ M) (hn : n ∈ M)
    (d : Iteration (together W P Q) n t e R B₀ V Γ)
    (ie : i ∈ e) (k : pair i K ∈ B₀) (N : Code P)
    (eq : let C := (Prefix.stage d (W.down d.em ie)).carrier
      wire M (prod t t) C R i = pull M (prod t t) C
        (lifted W P Q n t (heights P B ht N))) :
    let A := together W P Q
    let C := Prefix.stage d (W.down d.em ie)
    let F := guest M t C.carrier K
    let Z := pull M (prod t t) C.carrier (host M t A.carrier)
    let U := wire M (prod t t) C.carrier R i
    ∃ Nw Ng Nh : Code C, ReadsTable C U Nw ∧ ReadsTable C F Ng ∧ ReadsTable C Z Nh ∧
      ∀ G : Set C.Conditions, Generic C G →
        let Ga := baseFilter A C G
        let Gp := front W P Q Ga
        Generic A Ga ∧ Generic P Gp ∧ ReflexiveGraph t (Ng.get G) ∧
        (∀ x ∈ t, ∀ y ∈ t, x ∈ y →
          (pair x y ∈ Ng.get G ↔ ∃ p ∈ G, pair (pair x y) p.val ∈ K)) ∧
        (∀ a ∈ prod t t, a ∈ Nh.get G ↔ ∃ p ∈ Ga, HostBit M a p.val) ∧
        (∀ x ∈ t, ∀ z ∈ t, (∃ p ∈ G, One M C.carrier C.orderCode U t p.val (image x z)) ↔
          x ∈ z ∧ ∃ s ∈ t, Index M n t x s ∧ TraceAt (extension P Gp) t (N.get Gp) s z) ∧
        ∀ x ∈ t, ∀ y ∈ t, ∀ z ∈ t, ∀ w ∈ t, (∃ p ∈ G,
          Two M C.carrier C.orderCode F Z t p.val (image x z) (image y w)) ↔
            (x = y ↔ z = w) ∧ (pair x y ∈ Ng.get G ↔ pair z w ∈ Nh.get G) := by
  intro A C F Z U
  have km := (books_iff.mp (pair_mem_prod.mp (d.schedule.1.1 k)).2).2.1
  obtain ⟨Nw,Nh,u,l,r⟩ := host_read W B P Q ht hn d ie N eq
  obtain ⟨Ng,_,b,_,p⟩ := graph_names C B ht km
  have fm := guest_mem W ht C.carrier_mem km
  have zm := pull_mem W (W.prod ht ht) C.carrier_mem (host_mem W ht A.carrier_mem)
  refine ⟨Nw,Ng,Nh,u,b,l,?_⟩
  intro G g Ga Gp
  obtain ⟨a,e,h,y⟩ := r G g
  obtain ⟨t,k,_⟩ := p g
  exact ⟨a,e,t,k,h,y,fun _ hx _ hy _ hz _ hw => pair_read W ht hx hy hz hw g fm zm b l⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Placement
end
