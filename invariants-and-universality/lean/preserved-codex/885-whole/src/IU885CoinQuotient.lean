import IU885FairImage
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000


variable {c f μ Q p q R A B : M}

theorem FairImage.free (v : FairImage Q p μ R) (s : Scope μ Q p)
    (j : QuotientProjection Q p) (g : Law c f μ) (ad : AD M) : Nonprincipal Q R := by
  intro q l e
  obtain ⟨A,a,k⟩ := fibre_null g ad s l
  have u : Back p (pair q q) A := by
    intro x
    constructor
    · intro h
      have r := (k _).mp h
      exact ⟨(j.1.val r).1,q,r,pair_spec.mpr (.inl rfl)⟩
    rintro ⟨_,y,r,z⟩
    obtain rfl : y = q := or_self_iff.mp (pair_spec.mp z)
    exact (k _).mpr r
  have d := (v.read s j.1 ((v _).mp e).1 u).mp e
  have b := g.event a
  exact s.distinct (IU851.Join.host (model M))
    (complete_unique (g.fair ad).1.1 d ⟨b.1,A,A,b,b,sub_self _,sub_self _,a,a⟩)

theorem FairImage.null_iff (v : FairImage Q p μ R) (s : Scope μ Q p)
    (j : QuotientProjection Q p) (g : Law c f μ) (ad : AD M)
    (b : Sub B Q) (u : Back p B A) :
    ¬B ∈ₘ R ↔ Complete μ A ∅ₘ := by
  have r := v.read s j.1 b u
  exact ⟨fun m => (invariant_dichotomy g ad s (pre_invariant j u)).resolve_left (mt r.mpr m),
    fun k e => s.distinct (IU851.Join.host (model M))
      (complete_unique (g.fair ad).1.1 (r.mp e) k)⟩

theorem coin_quotient (v : FairImage Q p μ R) (s : Scope μ Q p)
    (j : QuotientProjection Q p) (g : Law c f μ) (ad : AD M) :
    Ultra Q R ∧ Nonprincipal Q R ∧ RepresentativeLaw Q p R μ := by
  have a := v.ultra s j.1 g ad (fun _ _ => pre_invariant j)
  have z := IU851.Join.host (model M)
  have i := IU851.Join.lift_indicator (M:=model M) Q R
  have u := IU851.Join.ultrafilter (ultra851 a)
  have l := (g.fair ad).1.1
  refine ⟨a,v.free s j g ad,⟨l,
    (IU845.indicator_probability z s u (IU845.complete_ad z s.1 s.2.1 u) i).1,?_⟩,
    g.full,l.countable z s⟩
  intro B b
  obtain ⟨A,t⟩ := back p B
  by_cases k : B ∈ₘ R
  · exact ⟨A,_,t,(v.read s j.1 b t).mp k,(i.2 _ b _).mpr (.inl ⟨k,rfl⟩)⟩
  exact ⟨A,_,t,(v.null_iff s j g ad b t).mp k,(i.2 _ b _).mpr (.inr ⟨k,rfl⟩)⟩
