import IU885Degrees
/-! The fair law on degrees and its identity lift from the eventual-equality quotient. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000


variable {D Q p d L R H μ B A c f : M}

def ImageOf (Q R D L H : M) := MapOn H Q D ∧
  ∀ A B, Sub A D → IU845.Pre Q H A B → (A ∈ₘ L ↔ B ∈ₘ R)

def Lifts (p d H G : M) := ∀ x y q r, edge p x q → edge G x y → edge d y r → edge H q r

def Liftable (p d H : M) := ∃ G, BorelMap G ∧ Lifts p d H G

theorem identity_lift (a : Projects p d H) : Liftable p d H := by
  obtain ⟨I,t,k⟩ := graph_of (a:=power (ωₘ : M)) (b:=power ωₘ) (fun x y => y = x)
    (by iu884_formula) (fun x hx => ⟨x,hx,rfl⟩) (fun _ _ _ _ e f => e.trans f.symm)
  refine ⟨I,⟨t,?_⟩,?_⟩
  · intro A B b w
    have r : B = A := by
      apply ZF.ext
      intro x
      by_cases l : x ∈ₘ power ωₘ
      · exact pre_iff t w ((k x x).mpr ⟨l,rfl⟩)
      exact iff_of_false (fun y => l ((w _).mp y).1) (fun y => l (b.1 _ y))
    exact r.symm ▸ b
  intro x y q r e l k'
  obtain rfl : y = x := ((k x y).mp l).2
  exact a _ _ _ e k'

theorem project_image (a : FairImage Q p μ R) (b : FairImage D d μ L)
    (j : QuotientProjection Q p) (t : DegreeMap D d) (h : MapOn H Q D)
    (k : Projects p d H) : ImageOf Q R D L H := by
  refine ⟨h,fun A B v u => ?_⟩
  have sub : Sub B Q := fun _ m => ((u _).mp m).1
  rw [a,b,and_iff_right v,and_iff_right sub]
  constructor
  · rintro ⟨N,n,r⟩
    refine ⟨N,n,fun x q l w => ?_⟩
    obtain ⟨y,e⟩ := t.1.2.1 _ (j.1.val l).1
    exact r _ _ e (mt (pull_iff h u (k _ _ _ l e)).mpr w)
  rintro ⟨N,n,r⟩
  refine ⟨N,n,fun x y e w => ?_⟩
  obtain ⟨q,l⟩ := j.1.2.1 _ (t.1.val e).1
  exact r _ _ l (mt (pull_iff h u (k _ _ _ l e)).mp w)

theorem degree_law (j : QuotientProjection Q p) (t : DegreeMap D d)
    (v : FairImage Q p μ R) (s : Scope μ Q p) (g : Law c f μ) (ad : AD M) :
    ∃ L H, FairImage D d μ L ∧ Ultra D L ∧ ImageOf Q R D L H ∧ Projects p d H ∧
      Liftable p d H := by
  obtain ⟨L,b⟩ := fair_image D d μ
  obtain ⟨H,h,k⟩ := project j t
  refine ⟨L,H,b,b.ultra s t.1 g ad ?_,project_image v b j t h k,k,identity_lift k⟩
  intro A B u
  refine ⟨fun _ y => ((u _).mp y).1,fun x y r f e => ?_⟩
  obtain ⟨q,l⟩ := t.1.2.1 _ (power_spec.mpr r)
  exact (pre_iff t.1 u l).trans (pre_iff t.1 u (same_degree t l f e)).symm
