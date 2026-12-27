import IUS73Frozen
/-! The fixed internal set of computed rows is contained in the fixed
internal essential set. All comparisons hold on one set of vectors. -/
open IU16410 IU823FO IU881 IU821FO IU873 Classical
noncomputable section
namespace IU873Support
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x y z : Γ → Real M}
variable {I a H : M.obj} {b : Real M}

def computed (I a H : M.obj) :=
  IU881.cut M I (fun j => Fair M (hits I a H (asN M j)))

theorem computedD (I a H : M.obj) :
    D (base M) fun j => Fair M (hits I a H (asN M j)) := by
  apply fairD
  intro Δ B l t u v
  exact hitsD _ _ _ (Num.norm ((V.root M).pull u)) v

theorem computed_mem (I a H : M.obj) (i : N M) :
    M.mem i.v (computed I a H) ↔ M.mem i.v I ∧ Fair M (hits I a H i) := by
  rw [computed,mem_cut _ (computedD _ _ _),asN_v]

theorem computed_sub (ad : AD M) (d : lists M I a) (h : ImageLaw I a H b) :
    M.sub (computed I a H) (essentials I a H) := by
  intro j t
  have v := (mem_cut _ (computedD I a H) _).mp t
  let i : N M := ⟨j,lists_sub d _ v.1⟩
  have u := ((computed_mem _ _ _ i).mp t).2
  obtain ⟨z,q,r⟩ := fair_nonempty (fair_both u (omitted_all ad h))
  exact r i v.1 q

theorem joint_computed (ad : AD M) (I a H : M.obj) :
    Fair M (fun z => ∀ i : N M, M.mem i.v I →
      (hits I a H i z ↔ M.mem i.v (computed I a H))) := by
  let F := fun (i : N M) z => M.mem i.v I ∧ ¬ (hits I a H i z ↔ M.mem i.v (computed I a H))
  have t : ChoiceDef M F := fun i z => (i.v.mem (V.const _)).and
    ((hitsD _ _ _ i z).iff (i.v.mem (V.const _))).neg
  apply (fair_iff _).mpr
  intro k
  apply (thin_sum (k:=k) ad t ?_).sub
  · intro z q
    obtain ⟨i,u⟩ := not_forall.mp q
    exact ⟨i,not_imp.mp u⟩
  intro i
  rcases zero_one ad (P:=hits I a H i) (fun z => hitsD _ _ _ (Num.const _) z)
    (hits_stable _ _ _ _) with p|p
  · exact ((fair_iff _).mp p _).sub fun _ u v => u.2 ⟨fun _ =>
      (computed_mem _ _ _ _).mpr ⟨u.1,p⟩,fun _ => v⟩
  have q : ¬ M.mem i.v (computed I a H) := by
    intro v
    obtain ⟨_,e,l⟩ := fair_nonempty (fair_both p (((computed_mem _ _ _ _).mp v).2))
    exact e l
  exact ((fair_iff _).mp p _).sub fun _ u v => u.2 ⟨fun e => (v e).elim,fun l => (q l).elim⟩

def Agreement (I a H K : M.obj) (l : Listing M (essentials I a H)) (v : M.obj) :=
  read M H v = read M K (l.restrictVec v) ∧
  ∀ i : N M, M.mem i.v I → (ComputesRow H i v ↔ M.mem i.v (computed I a H))

theorem agreesD (I a H K : M.obj) (l : Listing M (essentials I a H)) :
    D (base M) (Agreement I a H K l) := by
  let v := V.root M
  have t : V (base M) (fun x => l.restrictVec x) :=
    vgraph (V.const _) (v.up.rd ((V.const l.graph).rd (V.last _)))
  apply D.and (((V.const H).rd v).eq ((V.const K).rd t))
  apply D.allN
  let i := Num.norm (V.last (base M))
  apply D.imp (i.v.mem (V.const _))
  refine D.iff ?_ (i.v.mem (V.const _))
  apply IU881.allR
  let r := RV.view (V.last (base M).up)
  exact ((V.degree r).eq (v.up.up.rd i.up.v)).imp (belowD r ((V.const H).rd v.up.up))

theorem row_hits (H a : M.obj) {i : N M} (t : M.mem i.v I) (z : Real M) :
    ComputesRow H i (vector M I a z) ↔ hits I a H i z := by
  rw [ComputesRow,input_degree _ _ t]
  exact ⟨fun p => p _ rfl,fun p x e y v => ((degree_eq _ _).mp e).1.trans (p y v)⟩

theorem common_set (ad : AD M) (d : lists M I a) (h : ImageLaw I a H b) :
    ∃ (l : Listing M (essentials I a H)) (K D₀ : M.obj),
      l.Factors I a H K ∧ M.mem D₀ (coins M I a) ∧ Determines I a H D₀ ∧
      ∀ v, M.mem v D₀ → Agreement I a H K l v := by
  obtain ⟨l,K,u⟩ := factors ad d h
  let D₀ := IU881.cut M (vectors M I) (Agreement I a H K l)
  have r (v) : M.mem v D₀ ↔ M.mem v (vectors M I) ∧ Agreement I a H K l v :=
    mem_cut _ (agreesD _ _ _ _ _) _
  have w (v) (t : M.mem v D₀) := ((r v).mp t).2
  refine ⟨l,K,D₀,u,(mem_coins _ _ _).mpr ⟨fun _ t => ((r _).mp t).1,?_⟩,?_,w⟩
  · apply fair_mono (fair_both u.2 (joint_computed ad I a H))
    intro z v
    exact (r _).mpr ⟨vector_in _ _ _,v.1,fun i t => (row_hits H a t z).trans (v.2 i t)⟩
  intro v z p q e
  have g : l.restrictVec v = l.restrictVec z := by
    apply maps_ext (l.restrict_maps (essentials_sub _ _ _)
      ((mem_vectors _ _).mp (((r _).mp p).1))) (l.restrict_maps (essentials_sub _ _ _)
      ((mem_vectors _ _).mp (((r _).mp q).1)))
    intro j t
    let i : N M := ⟨j,nat_sub l.m _ t⟩
    rw [l.restrict_read _ (r:=i) t,l.restrict_read _ (r:=i) t]
    exact e _ (l.maps.2 _ t)
  rw [(w v p).1,(w z q).1,g]

theorem support_iff (ad : AD M) (d : lists M I a) (h : ImageLaw I a H b) :
    SupportFacts I a H ↔ computed I a H = essentials I a H := by
  constructor
  · intro f
    apply M.ext
    intro j
    refine ⟨computed_sub ad d h _,fun t => ?_⟩
    let i : N M := ⟨j,essentials_nat d H j t⟩
    have m := essentials_sub _ _ _ _ t
    exact (computed_mem _ _ _ i).mpr ⟨m,(row_test _ _ i m).mp (f.2.2 i t)⟩
  intro q
  refine ⟨finite_essentials ad d h,supports ad d h,fun i t => ?_⟩
  rw [← q] at t
  obtain ⟨u,w⟩ := (computed_mem _ _ _ _).mp t
  exact (row_test _ _ _ u).mpr w
end IU873Support
