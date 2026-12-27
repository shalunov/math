import IU885Schedule
import IU885ContinuousBlocks

/-! An actual internal sequence of least-coded, individually balanced
successive clopen tests. No independence or conditional law is asserted. -/
namespace InvariantsUniversality.Internal884.Q885
open ZF InvariantsUniversality.Internal884.Bind Transfer
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {Q W p ρ g L S C F R i m n A : M}

def Successive (g ρ F R : M) :=
  MapOn F ωₘ ωₘ ∧ edge F ∅ₘ ∅ₘ ∧ BlockSequence R ∧
  ∀ i A, edge R i A → ∃ m n, edge F i m ∧ edge F (succ i) n ∧ Sub i m ∧
    m ∈ₘ n ∧ ChosenBlock g ρ m n A

theorem RepresentativeLaw.successive (h : RepresentativeLaw Q p W ρ) (b : QuotientProjection Q p)
    (w : Nonprincipal Q W) (u : WordIndex L g) : ∃ F R, Successive g ρ F R := by
  obtain ⟨C,k⟩ := h.schedule b w u
  obtain ⟨S,r,j⟩ := graph_of (a:=ωₘ) (b:=ωₘ) (fun m n => ∃ A, Pick C m n A)
    (by iu884_formula)
    (by
      intro m a
      obtain ⟨n,A,e⟩ := h.chosen b w u a
      exact ⟨n,e.info.1,A,(k _ _ _).mpr ⟨a,e⟩⟩)
    (by
      rintro m _ n l ⟨_,a⟩ ⟨_,v⟩
      exact ((((k _ _ _).mp a).2).unique u ((k _ _ _).mp v).2).1)
  have incr (m n : M) (e : edge S m n) : m ∈ₘ n := by
    obtain ⟨_,A,v⟩ := (j m n).mp e
    exact ((k m n A).mp v).2.info.2.1
  obtain ⟨F,d⟩ := iter_exists zero_nat r
  obtain ⟨R,a,y⟩ := graph_of (a:=ωₘ) (b:=power (power ωₘ))
    (fun i A => ∃ m n, edge F i m ∧ Pick C m n A) (by iu884_formula)
    (by
      intro i l
      obtain ⟨m,e⟩ := d.1.2.1 i l
      have v := (d.1.val e).2
      obtain ⟨n,A,o⟩ := h.chosen b w u v
      exact ⟨A,power_spec.mpr o.info.2.2.1.1,m,n,e,(k _ _ _).mpr ⟨v,o⟩⟩)
    (by
      rintro i _ A B ⟨_,_,e,j'⟩ ⟨_,_,f,y'⟩
      obtain rfl := d.1.2.2 _ _ _ e f
      exact ((((k _ _ _).mp j').2).unique u ((k _ _ _).mp y').2).2)
  refine ⟨F,R,d.1,d.2.1,⟨a,?_⟩,?_⟩
  · intro i A e
    obtain ⟨_,m,n,t,v⟩ := (y _ _).mp e
    obtain ⟨l,_,_,D,o⟩ := ((k _ _ _).mp v).2.info
    exact ⟨m,n,D,iter_lower r incr d t,l,o⟩
  intro i A e
  obtain ⟨l,m,n,t,v⟩ := (y _ _).mp e
  have q := ((k _ _ _).mp v).2
  have s := (j m n).mpr ⟨(d.1.val t).2,A,v⟩
  exact ⟨m,n,t,d.next l t s,iter_lower r incr d t,q.info.2.1,q⟩

theorem Successive.continuous_lift (a : Successive g ρ F R) :
    ∃ G, MapOn G (power ωₘ) (power ωₘ) ∧ ContinuousBits G (power ωₘ) ∧
      (∀ x y, edge G x y → ReadBlocks R x y) ∧
      ∀ x y r s, edge G x r → edge G y s → EZero x y → EZero r s := by
  have h := a.2.2.1
  obtain ⟨G,w,t⟩ := h.graph
  exact ⟨G,w,h.continuous w t,t,fun _ _ _ _ => h.ezero w t⟩
end InvariantsUniversality.Internal884.Q885
