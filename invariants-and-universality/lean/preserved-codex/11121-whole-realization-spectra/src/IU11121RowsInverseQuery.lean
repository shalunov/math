import IU11121RowsJointReading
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


open IU16410.CohenRealization IU11122

theorem horizontal (bi : BorelI V.toSets i b) (prod : Product V.toSets i b i b p d)
    (mr : V.mem r i) : ∃ h, Meas V.toSets i b p d h ∧
      ∀ x, V.mem x i → V.app h x = V.ordered x r := by
  have sig := bi.2.1
  obtain ⟨s,hs⟩ := V.relate i i (V.env r) (fun v => v 1 = v 2) (by sets16410)
  obtain ⟨g,mg,rg⟩ := select hs (fun _ _ => ⟨_,mr,rfl⟩)
  have gc : Meas V.toSets i b i b g := by
    apply ray_meas sig (interval_rays bi) mg
    · intro q
      apply obs_congr (obs_const sig (V.mem q r))
      intro x mx
      rw [show V.app g x = r from rg _ mx]
  obtain ⟨h,ph⟩ := graph_point prod.1 mg
  exact ⟨h,graph_observation sig prod gc ph,fun x mx => (ph.2 _ mx).trans
    (congrArg (V.ordered x) (rg _ mx))⟩

def GapAt (V : ZFCModel.{0}) (f r q z : V.obj) :=
  ∃ x y s, z = V.ordered x y ∧ V.mem q y ∧ V.atPair f q s ∧ V.atPair s x r

def InverseBit (V : ZFCModel.{0}) (H o f t z : V.obj) :=
  ∃ r, V.mem r H ∧ V.mem t r ∧ ∃ q, V.mem q o ∧ GapAt V f r q z

theorem gap_observed (bi : BorelI V.toSets i b) (prod : Product V.toSets i b i b p d)
    (mf : V.Map f o d) (mr : V.mem r i) (mq : V.mem q o) :
    Observed V p d (GapAt V f r q) := by
  obtain ⟨h,mh,rh⟩ := horizontal bi prod mr
  obtain ⟨a,ma,pre⟩ := mh.2 _ (mf.2 _ mq).1
  obtain ⟨w,mw,rw⟩ := obs_ray (interval_rays bi) q
  obtain ⟨s,hs⟩ := V.cartesian a w
  refine ⟨s,prod.2.2.1 _ ⟨_,_,ma,mw,hs⟩,?_⟩
  intro z mz
  obtain ⟨x,y,mx,my,rfl⟩ := (prod.1 _).mp mz
  rw [prod_mem hs,pre,rh _ mx,rw _ my]
  constructor
  · rintro ⟨⟨_,m⟩,k⟩
    exact ⟨_,_,_,rfl,k,(mf.2 _ mq).2,m⟩
  rintro ⟨_,_,_,eq,k,u,v⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
  rw [map_at mf u]
  exact ⟨⟨mx,v⟩,k⟩

theorem inverse_observed (lb : Leb V.toSets i b μ) (prod : Product V.toSets i b i b p d)
    (mf : V.Map f (V.app μ i) d) (base : RayBase V i H) (en : Enumerated V H) (t : V.obj) :
    Observed V p d (InverseBit V H (V.app μ i) f t) := by
  let R : GroundRelation V := fun s r z => V.mem (s 0) r ∧
    ∃ q, V.mem q (s 1) ∧ GapAt V (s 2) r q z
  have dr : InternallyCodedRelation V R := by
    intro idx r z
    unfold R GapAt
    sets16410
  refine obs_some prod.2.1 en dr (push t (push (V.app μ i) (V.env f))) ?_
  intro r mr
  let S : GroundRelation V := fun s q z => GapAt V (s 0) (s 1) q z
  have ds : InternallyCodedRelation V S := by
    intro idx q z
    unfold S GapAt
    sets16410
  exact obs_and prod.2.1 (obs_const prod.2.1 (V.mem t r))
    (obs_some prod.2.1 (unit_enumerated lb) ds (push f (V.env r))
      fun _ m => gap_observed lb.1 prod mf (base.1 _ mr) m)

end
end IU11121.Spectra.FreshRows
