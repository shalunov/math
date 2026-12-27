import IU11121RecursiveRestriction
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

def Law (V : ZFCModel.{0}) (i b μ p d ρ : V.obj) :=
  Leb V.toSets i b μ ∧ Product V.toSets i b i b p d ∧ Probability V.toSets p d ρ ∧
  RectangleLaw V b μ ρ ∧
  ∃ j x e g z, PlaneSample V j x e g i b μ p d z ρ

theorem law (V : ZFCModel.{0}) : ∃ i b μ p d ρ, Law V i b μ p d ρ := by
  obtain ⟨j,x,e,_,_,g,P⟩ := internal_product V V.two
  obtain ⟨y,B,C,E,G,r,i,b,μ,Q,rank,unit,lb,dist,_⟩ := binary_lebesgue V
  obtain ⟨p,d,z,ρ,ind⟩ := plane_law P.asData Q dist P.complete rank
  have ps : PlaneSample V j x e g i b μ p d z ρ := ⟨y,B,C,E,G,r,Q,rank,unit,lb,dist,ind⟩
  exact ⟨i,b,μ,p,d,ρ,lb,ind.2.2.1,ind.2.2.2.1.1,rectangle_law P.asData ps,
    j,x,e,g,z,ps⟩

def Weights (V : ZFCModel.{0}) (i b μ p d ρ a f g w : V.obj) :=
  Law V i b μ p d ρ ∧ V.mem a d ∧ V.Map f i b ∧ (∃ u, V.Map g i u) ∧
  (∀ x, V.mem x i → SectionAt V.toSets i a x (V.app f x) ∧
    V.app g x = V.app μ (V.app f x) ∧ Cut V.toSets (V.app g x)) ∧
  w = V.app ρ a ∧ Cut V.toSets w

theorem weigh (law : Law V i b μ p d ρ) (ha : V.mem a d) :
    ∃ f g w, Weights V i b μ p d ρ a f g w := by
  obtain ⟨f,mf,sf⟩ := sections law.1.2.1.1 law.2.1 ha
  obtain ⟨u,mμ⟩ := law.1.2.1.2.1
  obtain ⟨T,hT⟩ := V.relate i u (push f (V.env μ))
    (fun z => ∃ y, V.atPair (z 2) (z 0) y ∧ V.atPair (z 3) y (z 1)) (by sets16410)
  obtain ⟨g,mg,val⟩ := select hT (by
    intro x hx
    have h := mμ.2 _ (mf.2 _ hx).1
    exact ⟨_,h.1,_,(mf.2 _ hx).2,h.2⟩)
  refine ⟨f,g,_,law,ha,mf,⟨u,mg⟩,?_,rfl,law.2.2.1.2.2.1 _ ha⟩
  intro x hx
  obtain ⟨y,m,yv⟩ := val x hx
  change V.atPair f x y at m
  have eq : V.app g x = V.app μ (V.app f x) := by
    rw [map_at mf m]
    exact (map_at mμ yv).symm
  exact ⟨sf x hx,eq,by rw [eq]; exact law.1.2.1.2.2.1 _ (mf.2 _ hx).1⟩

theorem exact_read (rank : Ranked V C) (pr : ProdSet V.toSets i i p)
    (sub : V.sub a p) (sub' : V.sub e p)
    (u : Decodes V i A B C n a) (v : Decodes V i A B C n e) : a = e := by
  apply V.laws.ext
  intro z
  by_cases h : V.mem z p
  · obtain ⟨x,y,hx,hy,rfl⟩ := (pr _).mp h
    obtain ⟨s,hs,ts⟩ := u x y hx hy
    obtain ⟨t,ht,tt⟩ := v x y hx hy
    obtain rfl := rank.unique hs ht
    exact ts.symm.trans tt
  exact iff_of_false (mt (sub _) h) (mt (sub' _) h)

end
end IU11121.Spectra.Recursive
