import IU885Conull
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000


variable {c f μ Q p A B D x y q : M}

theorem invariant_dichotomy (g : Law c f μ) (ad : AD M) (s : Scope μ Q p)
    (e : InvariantEvent A) :
    Complete μ A (IU851.Join.full (model M)) ∨ Complete μ A ∅ₘ := by
  obtain ⟨ν,h⟩ := donor_exists ad
  obtain ⟨P,v,i⟩ := g.bij.inj.image e.1
  obtain ⟨X,u,b,r,t,l⟩ := homogeneous ad h.1 (P:=P) (fun _ k => (g.carrier _).mp (v _ k))
  obtain ⟨T,a,j,w⟩ := solid g.toBinaryChart h b r t
  obtain ⟨C,y'⟩ := saturated T
  have z := IU851.Join.host (model M)
  have cb := sat_borel w y'
  have m : ∀ x, x ∈ₘ C → ∃ y d, y ∈ₘ T ∧ (x ∈ₘ A ↔ d ∈ₘ P) ∧ d ∈ₘ X := by
    intro x k
    obtain ⟨tx,y,hy,eq⟩ := (y' _).mp k
    obtain ⟨d,a'⟩ := g.bij.1.2.1 _ (w.1 _ hy)
    exact ⟨y,d,hy,(e.2 _ _ tx (power_spec.mp (w.1 _ hy)) eq).trans
      (g.bij.inj.read_image i a').symm,(j _).mpr ⟨y,hy,a'⟩⟩
  rcases l with l|l
  · refine .inl ⟨e.1,C,power ωₘ,cb,bor_full M,?_,e.1,sat_full g ad s w y',g.full⟩
    intro x k
    obtain ⟨_,_,_,v',d⟩ := m _ k
    exact v'.mpr (l _ d)
  obtain ⟨D,d⟩ := z.hasDiff (power ωₘ) C
  obtain ⟨be,ze⟩ := IU845.scopeEmptyValue z s
  refine .inr ⟨e.1,∅ₘ,D,be,IU845.Borel.diff s.1 (bor_full M) cb z d,
    fun _ k => (s.2.2.2.1 _ k).elim,?_,ze,sat_null g ad s w y' d⟩
  intro x k
  refine (d _).mpr ⟨e.1 _ k,fun a' => ?_⟩
  obtain ⟨_,_,_,v',t'⟩ := m _ a'
  exact l _ t' (v'.mp k)

theorem pre_iff (j : MapOn p (power ωₘ) Q) (b : Back p B A)
    (t : edge p x q) : x ∈ₘ A ↔ q ∈ₘ B := by
  constructor
  · intro k
    obtain ⟨_,q',r,v⟩ := (b _).mp k
    exact j.2.2 _ _ _ r t ▸ v
  exact fun k => (b _).mpr ⟨(j.val t).1,q,t,k⟩

theorem same_class (j : QuotientProjection Q p) (t : edge p x q)
    (hy : Tape y) (h : EZero x y) : edge p y q :=
  ((j.2.2 q (j.1.val t).2).2.1 _).mpr ((((j.2.1 x q).mp t).2 _).mpr ⟨hy,h⟩)

theorem pre_invariant (j : QuotientProjection Q p) (b : Back p B A) : InvariantEvent A := by
  refine ⟨fun _ k => ((b _).mp k).1,fun x y hx hy e => ?_⟩
  obtain ⟨q,t⟩ := j.1.2.1 _ (power_spec.mpr hx)
  exact (pre_iff j.1 b t).trans (pre_iff j.1 b (same_class j t hy e)).symm
