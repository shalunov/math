import IU13BSparseSurvival

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
variable {M : ZFCModel.{0}} {w : Stock V} {w' : Stock M}


theorem promote [Countable V.obj] (sys : System V P L T D φ ψ)
    (c : Cut V P V.empty Q) (d : Cut V P (V.succ V.empty) R)
    (ha : V.mem a V.omegaOne) (nz : V.mem V.empty a) (k : Cut V P a J)
    (N : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (h : BaseGraph N Q R f) (w : InhabitedTrace N f A) : AtOne sys A := by
  obtain ⟨G,g,t,B,W,top,s,i,l⟩ := w
  obtain ⟨I,m⟩ := cut_exists V P V.omegaOne
  have o := V.laws.omegaTwo_spec.1.1
  have u := V.laws.omegaTwo_spec.2.1
  obtain ⟨Z,z,rfl⟩ := enlarge_filter sys.iter (o.1 _ u _ ha) k g
  let L₀ := Cross.graph (cut_order sys.iter.orderOn m)
  have b := segment_generic sys.iter u m z
  obtain ⟨j,e,_,_⟩ := RealRun.below_compose L₀ b N g
    (segment_twice k m (V.laws.omegaOne_spec.1.1.1 _ ha)).symm
  obtain ⟨t₁,B₁,W₁,v,y,d₀,r⟩ := push_event j top s i
  obtain ⟨f₀,x⟩ := base_graph L₀ Q R
  refine ⟨Q,R,I,c,d,m,f₀,x,_,b,t₁,B₁,W₁,v,y,d₀,?_⟩
  intro p q hp hq r₀
  obtain ⟨u,m₀,c₀⟩ := (x b p q hp hq).mp r₀
  have sub : V.sub (V.succ V.empty) a := fun i l =>
    ((V.mem_succ _ _).mp l).elim ((ord_mem V.laws.omegaOne_spec.1.1 ha).1 _ nz _)
      (fun b => b.symm ▸ nz)
  have test := (h g _ _ hp hq).mpr ⟨u,⟨m₀.1,cut_inside d k sub _ c₀.1⟩,c₀⟩
  have read := r _ (real_image (checkInclusion N g) hp)
  rw [e] at read
  exact read.trans (l p q hp hq test)

end IU13B1.Sparse
