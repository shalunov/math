import RiseFuse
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

theorem whole (it : Iteration V P L T D₀) : Cut V P V.omegaTwo P := by
  intro x
  refine ⟨fun m => ⟨m,?_⟩,fun m => m.1⟩
  obtain ⟨_,_,u,t⟩ := it.supports _ m
  exact fun _ h => u _ ((t _).mp h)

theorem include_chain (c : Chain V Q L f g) (l : V.sub Q P) :
    Chain V P L f g :=
  ⟨c.times,⟨c.rows.1,fun i m => ⟨l _ (c.rows.2 i m).1,(c.rows.2 i m).2⟩⟩,
    c.nested,c.desc,c.fixed,c.covers⟩

theorem restrict_common (it : Iteration V P L T D₀) (o : V.Ordinal a)
    (k : Cut V P a Q) (m : V.mem r Q) (n : V.mem d Q)
    (h : Bank13B2.common V P L r d) : Bank13B2.common V Q L r d := by
  obtain ⟨p,u,i,j⟩ := h
  obtain ⟨x,l⟩ := prefix_exists V p a
  have b := prefix_condition it u o l
  have y := (k _).mp m
  have z := (k _).mp n
  exact ⟨_,(k _).mpr ⟨b,prefix_early l⟩,
    (it.order _ _ b y.1).mpr (below_restrict o l ((it.order _ _ u y.1).mp i) y.2),
    (it.order _ _ b z.1).mpr (below_restrict o l ((it.order _ _ u z.1).mp j) z.2)⟩

def Scheduled (V : ZFCModel.{0}) (P Q L A f g : V.obj) :=
  ∀ D, V.mem D A → DenseOn V Q L D →
    ∃ i, V.mem i V.omega ∧ Promise V P L A D (V.app f i) (V.app g i)

theorem fused_master (it : Iteration V P L T D₀) (o : V.Ordinal a)
    (k : Cut V P a Q) (c : Chain V Q L f g) (s : Scheduled V P Q L A f g)
    (h : Threaded V f g q) : Reading.Master V Q L A q := by
  have sub : V.sub Q P := fun _ m => ((k _).mp m).1
  have l := include_chain c sub
  refine ⟨(k _).mpr ⟨thread_valid it l h,?_⟩,?_⟩
  · rintro x ⟨v,e⟩
    obtain ⟨i,m,_,u⟩ := (thread_at h).mp e
    exact ((k _).mp (c.rows.2 i m).1).2 _ ⟨v,u⟩
  intro D m d r n b
  obtain ⟨i,t,w⟩ := s D m d
  have z := (thread_least it l h (sub _ n)).mp b _ t
  obtain ⟨y,u,v,e⟩ := promised it (c.times.2 _ t).1 (l.rows.2 _ t).1 (sub _ n) z
    (fun _ j => sub _ (d.1 _ j)) w
  exact ⟨_,u,v,restrict_common it o k n (d.1 _ v) e⟩

theorem global_fusion (it : Iteration V P L T D₀) (c : Chain V P L f g)
    (s : Scheduled V P P L A f g) :
    ∃ q, Threaded V f g q ∧ Reading.Master V P L A q ∧
      ∀ i, V.mem i V.omega → V.atPair L q (V.app g i) := by
  obtain ⟨q,h⟩ := threads c
  exact ⟨_,h,fused_master it V.laws.omegaTwo_spec.1.1 (whole it) c s h,
    fun _ u => thread_desc it c h u⟩

end IU13B2.Dyadic.InternalTree.Rise
