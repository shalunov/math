import BanachPredicates1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Forcing
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary IU1795.Ordinary.Fourth IU1795.Ordinary.Weight
open IU1795.Ordinary.Normalize IU1795.Ordinary.Cauchy IU1795.Ordinary.Scalar
open IU1795.Ordinary.Banach IU1795.Ordinary.Density
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O : S.{u}}

variable {s : Scene M B} {a b c i j k z f X e m r o D Z K T : S.{u}}
  {d g : Weight.Raw.{u}}
set_option maxHeartbeats 1600000

variable {L : Line s.V s.N X} (ops : Operations L)

variable {α : Type (u+2)} [NormedAddCommGroup α] [NormedSpace ℝ α]
  {Y P h ν : S.{u}} {ev : Fourth.Evaluation s.V s.N Y P e m r Z D (normAddGroupNorm α)}

theorem vectorLaws (act : ActionOn L ev h) :
    Here.moduleOver s X Y m ops.rational ops.plus ops.times h := by
  obtain ⟨t,ht,rect,fn⟩ := act.graph
  refine ⟨⟨t,ht,fun z _ => rect z,fn⟩,?_,?_,?_,?_⟩
  · intro a ha x hx l
    have hx' := (rect (pairSet a x)).mpr ⟨a,ha,x,hx,.refl _⟩
    obtain ⟨z,hz,w⟩ := (fn.2 _ hx').1
    have r := act.atEdge _ _ _ w
    rw [ops.atRat 1 _ l,Rat.cast_one,one_smul] at r
    exact (PSet.Mem.congr_left (pairSet_congr (.refl _) ((ev.same _ hz _ hx).mpr r))).mp w
  · intro a _ c _ d _ x _ y _ z hz w hw ac cy az dw
    apply (ev.same _ hz _ hw).mpr
    rw [act.atEdge _ _ _ az,act.atEdge _ _ _ cy,act.atEdge _ _ _ dw,ops.mul.2.2 _ _ _ ac,mul_smul]
  · intro a _ x _ y _ z _ i _ j _ k hk w hw sum ax ay az ij
    apply (ev.same _ hk _ hw).mpr
    rw [act.atEdge _ _ _ az,ev.addition _ _ _ sum,ev.addition _ _ _ ij,act.atEdge _ _ _ ax,
      act.atEdge _ _ _ ay,smul_add]
  intro a _ c _ d _ x _ i _ j _ k hk w hw sum ax cx dx ij
  apply (ev.same _ hk _ hw).mpr
  rw [act.atEdge _ _ _ dx,ops.add.2.2 _ _ _ sum,ev.addition _ _ _ ij,act.atEdge _ _ _ ax,
    act.atEdge _ _ _ cx,add_smul]

omit [NormedSpace ℝ α] in
theorem readNorm (u : Measured L ev ν) :
    Here.metricNorm s X Y e D Z ν := by
  refine ⟨u.2.1,fun t ht x hx edge n k => ?_⟩
  change below D Z e x (rad s.N n k) ↔ ∃ r : ℚ, (r:ℝ) < dyad n k ∧ rat s.N r ∉ t
  rw [readsBelow ev ev.unit hx]
  change ‖ev.val e - ev.val x‖ < _ ↔ _
  rw [ev.zero,zero_sub,norm_neg,← u.2.2 _ _ edge]
  constructor
  · intro lt
    obtain ⟨a,ha,he⟩ := exists_rat_btwn lt
    exact ⟨a,he,fun q => ha.not_gt (((L.reads _ ht).2 a).mp q)⟩
  rintro ⟨a,ha,he⟩
  exact lt_of_le_of_lt (le_of_not_gt (fun v => he (((L.reads _ ht).2 a).mpr v))) ha

theorem readHomogeneous (act : ActionOn L ev h) (u : Measured L ev ν) :
    Here.homogeneous s X Y ops.rational ops.times ops.powers h ν := by
  intro a _ l _ j hj t ht z hz x _ y _ one ay xt yz pw
  obtain ⟨d,hd,edge⟩ := (ops.mul.2.1.2 _ ((prodPair ops.pairs).mpr ⟨hj,ht⟩)).1
  have eq : L.val d = L.val z := by
    rw [ops.mul.2.2 _ _ _ edge,ops.pow.2.2 _ _ _ pw,ops.atRat 1 _ one,powPositive,
      Rat.cast_one,max_self,Real.rpow_one,u.2.2 _ _ xt,u.2.2 _ _ yz,act.atEdge _ _ _ ay,
      norm_smul,Real.norm_eq_abs]
  exact (PSet.Mem.congr_left (pairSet_congr (.refl _) ((L.eq hd hz).mpr eq))).mp edge

end IU1795.Forcing
end
