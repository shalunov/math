import IU11121RowsJointLess
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem joint_quantile (l : Leb V.toSets i b μ) (prod : Product V.toSets i b i b p d)
    (ker : Kernel V.toSets i b y c Q) (tab : RayTable V i y c f r) :
    ∃ g, Meas V.toSets p d i b g ∧ ∀ x u, V.mem x i → V.mem u i →
      Quantile V i r (V.app Q x) u (V.app g (V.ordered x u)) := by
  obtain ⟨_,mQ⟩ := ker.1
  obtain ⟨T,hT⟩ := V.relate p i (push Q (push i (V.env r)))
    (fun z => ∃ x u ν, z 0 = V.ordered x u ∧ V.atPair (z 2) x ν ∧
      Quantile V (z 3) (z 4) ν u (z 1))
    (by unfold Quantile LT;sets16410)
  obtain ⟨g,mg,read⟩ := select hT (by
    intro t mt
    obtain ⟨x,u,mx,mu,rfl⟩ := (prod.1 _).mp mt
    obtain ⟨z,mz,h⟩ := quantile_point l (ker.2.1 _ mx) tab mu
    exact ⟨z,mz,x,u,_,rfl,(mQ.2 _ mx).2,h⟩)
  have ev (x u) (mx : V.mem x i) (mu : V.mem u i) :
      Quantile V i r (V.app Q x) u (V.app g (V.ordered x u)) := by
    obtain ⟨a,e,ν,h,k,t⟩ := read _ ((prod_mem prod.1).mpr ⟨mx,mu⟩)
    change V.ordered x u = V.ordered a e at h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) h
    change V.atPair Q x ν at k
    rw [map_at mQ k]
    exact t
  refine ⟨g,generated_read prod.2.1 l.1.2 mg ?_,ev⟩
  rintro a ⟨t,mt,ray⟩
  obtain ⟨e,me,he⟩ := joint_less l.1 prod ker (tab.2.1.2 _ mt).1
  refine ⟨_,me,?_⟩
  intro z
  have sub := (V.laws.power_spec _ _).mp (prod.2.1.1 _ me)
  by_cases mz : V.mem z p
  · obtain ⟨x,u,mx,mu,rfl⟩ := (prod.1 _).mp mz
    have m := (prod_mem prod.1).mpr ⟨mx,mu⟩
    rw [and_iff_right m,ray,and_iff_right (mg.2 _ m).1,
      (quantile_iff (ker.2.1 _ mx) tab).mp (ev _ _ mx mu) _ mt]
    exact he x u mx mu
  exact iff_of_false (fun h => mz (sub _ h)) (fun h => mz h.1)

theorem quantile_slice (l : Leb V.toSets i b μ) (prod : Product V.toSets i b i b p d)
    (ker : Kernel V.toSets i b y c Q) (mf : Meas V.toSets y c i b f)
    (tab : RayTable V i y c f r) (mg : V.Map g p i)
    (ev : ∀ x u, V.mem x i → V.mem u i →
      Quantile V i r (V.app Q x) u (V.app g (V.ordered x u)))
    (mx : V.mem x i) (ma : V.mem a b) (me : V.mem e c) (pre : Pre V.toSets y f a e) :
    ∃ s, V.mem s b ∧ V.app μ s = V.app (V.app Q x) e ∧
      ∀ u, V.mem u s ↔ V.mem u i ∧ V.mem (V.app g (V.ordered x u)) a := by
  obtain ⟨v,mv,val⟩ := slice_map l.2.1.1 prod mx
  obtain ⟨h,mh,eh⟩ := composite mv.1 mg
  have eq (u) (m : V.mem u i) : V.app h u = V.app g (V.ordered x u) := by
    rw [eh _ m,val _ m]
  have law := quantile_law l (ker.2.1 _ mx) mf tab mh (fun u m => by rw [eq _ m];exact ev _ _ mx m)
  obtain ⟨s,ms,hs,h⟩ := law.2 a e ma me pre
  exact ⟨_,ms,h,fun u => (hs u).trans (and_congr_right fun m => by rw [eq _ m])⟩

end
end IU11121.Spectra.FreshRows
