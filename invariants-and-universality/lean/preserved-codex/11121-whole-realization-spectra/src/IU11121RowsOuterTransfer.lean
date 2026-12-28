import IU11121RowsProbeBack
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem inverse_null (law : Law V i b μ p d ρ) (pr : Probability V.toSets p d ν)
    (joint : SampleJoint V i b p d ρ ν T h) (mK : Meas V.toSets p d i b K)
    (ms : V.mem S d) (ess : Essential V d ν A S) (mn : V.mem n d)
    (cov : ∀ z, V.mem z p → V.mem (V.app h z) A → V.mem z n) :
    ∃ B, V.mem B d ∧ V.app ν B = V.empty ∧ ∀ x u, V.mem x i → V.mem u i →
      ¬ V.atPair n x u → V.mem (V.app h (V.ordered x u)) S →
      V.app K (V.app h (V.ordered x u)) = u → V.mem (V.app h (V.ordered x u)) B := by
  have prod := law.2.1
  obtain ⟨l,ml,el⟩ := first_map law.1.2.1.1 prod
  obtain ⟨j,mj,ej⟩ := pair_map_meas pr.1 prod ml mK
  obtain ⟨k,mk,ek⟩ := measurable_follow mj joint.1
  obtain ⟨a,ma,ra⟩ := probe_consistent law.1 prod mk
  obtain ⟨v,mv,pv⟩ := mj.2 _ mn
  have al := sigma_field pr.1
  have mb := inO al (inM al ms ma) mv
  have zero := ess _ mb (fun _ m => ((onM _ _ _ _).mp ((onO _ _ _ _).mp m).1).1) (by
    intro z m hit
    obtain ⟨w,no⟩ := (onO _ _ _ _).mp m
    obtain ⟨s₀,a₀⟩ := (onM _ _ _ _).mp w
    have mp := event_subset pr.1 ms _ s₀
    obtain ⟨x,y,mx,my,rfl⟩ := (prod.1 _).mp mp
    have eq := (ra _ _ mx my).mp a₀
    apply no
    refine (pv _).mpr ⟨mp,cov _ (mj.1.2 _ mp).1 ?_⟩
    rw [ek _ mp,ej _ mp,el _ _ mx my] at eq
    rw [ej _ mp,el _ _ mx my,joint.2.2.1 _ _ mx (mK.1.2 _ mp).1,eq]
    exact hit)
  refine ⟨_,mb,zero,?_⟩
  intro x u mx mu no hit back
  have m := (prod_mem prod.1).mpr ⟨mx,mu⟩
  have y := (joint.1.1.2 _ m).1
  have mh := (joint.2.1.1.2 _ m).1
  have eq : V.app j (V.app h (V.ordered x u)) = V.ordered x u := by
    rw [ej _ mh,back,joint.2.2.1 _ _ mx mu,el _ _ mx y]
  refine (onO _ _ _ _).mpr ⟨(onM _ _ _ _).mpr ⟨hit,?_⟩,?_⟩
  · have r := ek _ mh
    rw [eq] at r
    rw [joint.2.2.1 _ _ mx mu] at r ⊢
    exact (ra _ _ mx y).mpr r
  intro k
  have l := ((pv _).mp k).2
  rw [eq] at l
  exact no l

/-- No countability assumption on the vertical sections of the relation. -/
theorem outer_transfer (law : Law V i b μ p d ρ) (test : PlaneGN V i b μ p d ρ)
    (sub : V.sub A p) (tr : NullTraces V i b μ i b A)
    (pr : Probability V.toSets p d ν) (mar : FirstMarginal V.toSets b i μ ν) :
    ∃ S, V.mem S d ∧ V.app ν S = V.empty ∧ V.sub A S := by
  obtain ⟨S,ms,_,inc,ess⟩ := essential_region pr pr.1.2.1 A
  obtain ⟨T,h,C,H,K,joint,mC,zC,base,mK,alt⟩ := probe_alternatives law pr mar
  obtain ⟨Z,mZ,zZ,probe⟩ := null_probes law pr mar tr ms ess joint.1 base
  obtain ⟨n,mn,zn,cov⟩ := trace_preimage law test joint tr
  obtain ⟨B,mB,zB,hit⟩ := inverse_null law pr joint mK ms ess mn cov
  have al := sigma_field pr.1
  have mj := inJ al mZ mB
  have zj := IU11122.null_patch_step pr mZ mB mj (onJ _ _ _) zZ zB
  obtain ⟨a,ma,pa⟩ := joint.2.1.2 _ ms
  obtain ⟨t,mt,pt⟩ := joint.2.1.2 _ mj
  have push := joint.2.2.2
  have zt := (push _ _ mj mt pt).symm.trans zj
  have m := inO al al.2.1 mC
  have mw := inJ al (inJ al m mn) mt
  have zw := IU11122.null_patch_step law.2.2.1 (inJ al m mn) mt mw (onJ _ _ _)
    (IU11122.null_patch_step law.2.2.1 m mn (inJ al m mn) (onJ _ _ _) zC zn) zt
  refine ⟨S,ms,(push _ _ ms ma pa).trans (null_down law.2.2.1 mw ma ?_ zw),
    fun _ k => inc _ (sub _ k) k⟩
  intro z k
  obtain ⟨mp,s⟩ := (pa _).mp k
  obtain ⟨x,u,mx,mu,rfl⟩ := (law.2.1.1 _).mp mp
  rw [onJ,onJ,onO,pt]
  by_cases c : V.atPair C x u
  case neg => exact .inl (.inl ⟨mp,c⟩)
  by_cases w : V.atPair n x u
  · exact .inl (.inr w)
  refine .inr ⟨mp,(onJ _ _ _ _).mpr ?_⟩
  rcases alt _ _ mx mu c with eq|⟨r,mr,eq⟩
  · exact .inr (hit _ _ mx mu w s eq)
  rw [joint.2.2.1 _ _ mx mu,← eq] at s ⊢
  exact .inl (probe _ _ mx mr s)

end
end IU11121.Spectra.FreshRows
