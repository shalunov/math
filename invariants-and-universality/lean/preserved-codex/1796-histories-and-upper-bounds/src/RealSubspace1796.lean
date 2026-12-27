import RealGuest1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {S A f m L σ τ d x : M.obj} (G : GroupCode M)

theorem RealLine.recover (o : RealLine s S f m L) (ab : Magnitude M S s.R A)
    (u : RealNormed G s S A f m τ d) :
    ∃ σ, NormSpace G s.Q s.R s.f s.g s.w σ d ∧ SignedAction G s.Q s.R S σ τ := by
  obtain ⟨ρ,h,r⟩ := o.restrict G u
  have pos {i} (g : M.mem i s.R) := (positive_rep (⟨i,g⟩ : MagnitudeCut s)).mem o.signed
  refine ⟨ρ,⟨s.coeff,u.abelian,u.norm,h,?_,?_⟩,r⟩
  · constructor
    · intro y hy
      rw [← r.pos _ _ s.coeff.zero hy]
      exact u.laws.zero _ hy
    · intro y hy
      have k := u.laws.one _ hy
      unfold positiveCode at k
      rw [MagnitudeCut.one_obj,r.pos _ _ s.coeff.one hy] at k
      exact k
    · intro a b y ha hb hy
      have l := o.pos_add ⟨a,ha⟩ ⟨b,hb⟩
      change joinVal M f (M.ordered M.empty a) (M.ordered M.empty b) =
        M.ordered M.empty (joinVal M s.f a b) at l
      rw [← r.pos _ _ (s.coeff.add.closed ha hb) hy,← l,← r.pos _ _ ha hy,← r.pos _ _ hb hy]
      exact u.laws.add _ _ _ (pos ha) (pos hb) hy
    · intro a b y ha hb hy
      have l := o.pos_mul ⟨a,ha⟩ ⟨b,hb⟩
      change joinVal M m (M.ordered M.empty a) (M.ordered M.empty b) =
        M.ordered M.empty (joinVal M s.g a b) at l
      rw [← r.pos _ _ (s.coeff.times.closed ha hb) hy,← l,← r.pos _ _ ha (h.mem G hb hy),
        ← r.pos _ _ hb hy]
      exact u.laws.mul _ _ _ (pos ha) (pos hb) hy
    intro a x' y ha hx hy
    rw [← r.pos _ _ ha (product_mem G hx hy),← r.pos _ _ ha hx,← r.pos _ _ ha hy]
    exact u.laws.dist _ _ _ (pos ha) hx hy
  intro a y ha hy
  have z : M.mem (M.ordered M.empty a) S := pos ha
  rw [← r.pos _ _ ha hy,u.homogeneous _ _ z hy,ab.2 _ _ _ z rfl]

def RealUniversal (s : ScalarSystem M) (S A f m P half : M.obj) :=
  ∃ E : GroupCode M, ∃ θ e t z, RealNormed E s S A f m θ e ∧ CutComplete E e ∧
    M.AtMost E.carrier M.K ∧ LocalNorm E s.Q s.R s.f e t z ∧ Metrizable E t ∧
    WeightLE E t M.K ∧ DensityLE E e M.K ∧ MidpointLaw E e s.f P θ half ∧
    ∀ (J : GroupCode M) α n, RealNormed J s S A f m α n → DensityLE J n M.K →
      MidpointLaw J n s.f P α half → ∃ i, LinearCopy J E S α θ n e i ∧
        ∀ x y, M.mem x J.carrier → M.mem y J.carrier →
          M.app e (difference E (M.app i x) (M.app i y)) = M.app n (difference J x y)

theorem RealLine.universal (o : RealLine s S f m L) {half P}
    (ab : Magnitude M S s.R A) (ha : M.mem half s.R)
    (k : UniversalCuts M s.Q s.R S A s.f s.g s.w P half) :
    RealUniversal s S A f m P (M.ordered M.empty half) := by
  obtain ⟨E,ρ,θ,e,t,z,sz,n,h,v,y,c,l,b,w,d',_,test,recv⟩ := k
  refine ⟨E,θ,e,t,z,⟨n.abelian,n.norm,h,v.action,o.module_laws E n v,y⟩,
    c,sz,l,b,w,d',test,?_⟩
  intro J α d' u den law
  obtain ⟨σ',n',act⟩ := o.recover J ab u
  refine recv J σ' α d' n' u.definite den ?_ act
  intro x' y' hx hy
  have q := law _ _ hx hy
  unfold MidpointTest at q
  rw [act.pos _ _ ha (product_mem J hx hy),
    act.pos _ _ ha (product_mem J hx (inverse_mem J hy))] at q
  exact q

end IU1796.History
