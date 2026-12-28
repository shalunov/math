import RiseSlice
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open Cross
variable {I J₀ α₀ β₀ : V.obj}

def Cofinal (V : ZFCModel.{0}) (a f : V.obj) :=
  ∀ x, V.mem x a → ∃ i, V.mem i V.omega ∧ V.sub x (V.app f i)

theorem exact_test (it : Iteration V P L T D₀) (ha : V.mem a V.omegaTwo)
    (k : Cut V P a Q) (c : Chain V Q L f g) (h : Threaded V f g q)
    (cf : Cofinal V a f) (gen : Generic (internalOrder it.orderOn) G)
    (check : Meets V Q L (allShorter V G a Q)) :
    q ∈ G ↔ ∀ i, V.mem i V.omega → V.app g i ∈ G := by
  have l := include_chain c (P := P) (fun _ m => ((k _).mp m).1)
  have z := thread_valid it l h
  refine ⟨fun e _ n => gen.weaker _ e _ ⟨z,(l.rows.2 _ n).1,thread_desc it l h n⟩,?_⟩
  intro rows
  have iq : V.mem q Q := by
    refine (k _).mpr ⟨z,?_⟩
    rintro x ⟨v,e⟩
    obtain ⟨i,m,_,u⟩ := (thread_at h).mp e
    exact ((k _).mp (c.rows.2 i m).1).2 _ ⟨v,u⟩
  have listed : q ∈ allShorter V G a Q := by
    refine ⟨iq,?_⟩
    intro i m x r
    obtain ⟨j,b,v⟩ := cf _ m
    have u := (stable_below c h b v).mp r
    have w := V.laws.omegaTwo_spec.1.1.1 _ ha _ m
    obtain ⟨y,d,_⟩ := it.projections.restrict i w _ _ (l.rows.2 j b).1 u
    exact gen.weaker _ (rows j b) _ ⟨(l.rows.2 j b).1,y,d⟩
  rw [← (limit_test it ha k gen).mp check] at listed
  exact listed.1

open Reading
variable {π : V.obj} {forms : List Formula}

theorem read_limit (it : Iteration V P L T D₀) (ha : V.mem a V.omegaTwo)
    (k : Cut V P a Q) (M : Presentation (internalOrder (cut_order it.orderOn k)))
    (w : Setup M H A U F a b π τ d r v X Y Z forms)
    (c : Chain V Q L f g) (s : Scheduled V P Q L A f g) (cf : Cofinal V a f) :
    ∃ q, Reading.Master V M.carrier M.edges A q ∧ Threaded V f g q ∧
      ∀ {G : Set V.obj} (gen : Generic (internalOrder it.orderOn) G),
        let gen' := segment_generic it ha k gen
        let I := Stream V b (segment V G Q)
        let J := Shorter V π X Z I
        (Meets V Q L (allShorter V G a Q) →
          (q ∈ G ↔ ∀ i, V.mem i V.omega → V.app g i ∈ G)) ∧
        (q ∈ G → Hits V M.carrier M.edges A (segment V G Q) ∧
          Pass V π d r X Y I ∧
          (Pass V π d r X Y J ↔ LocalFilter V M.carrier M.edges A (Listed V A M.carrier a (segment V G Q))) ∧
          (Pass V π d r X Y J → I = J) ∧
          ∀ i, V.mem i V.omega →
            ((extension M gen').mem (IU11121.Extension.check M gen' i) (gen'.name τ) ↔ Scan V π v I i)) := by
  obtain ⟨q,h⟩ := threads c
  have m := fused_master it (ord_mem V.laws.omegaTwo_spec.1.1 ha) k c s h
  have y := (master_graph (cut_order it.orderOn k) M).mpr m
  refine ⟨q,y,h,?_⟩
  intro G gen gen' I J
  refine ⟨exact_test it ha k c h cf gen,?_⟩
  intro j
  have e : q ∈ segment V G Q := ⟨j,m.1⟩
  have z := master_hits M y gen' e
  obtain ⟨p,u⟩ := w.master_test y gen' e
  obtain ⟨_,l,t⟩ := w.check gen' (closed_cut it ha k gen)
  exact ⟨z,p,l,fun h₀ => (t h₀).1.mp z,u⟩

end IU13B2.Dyadic.InternalTree.Rise
