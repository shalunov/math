import SignedList1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {S A f m L P a T U p : M.obj}

def EligibleReal (s : ScalarSystem M) (S A f m P half : M.obj) (G : GroupCode M) (τ d : M.obj) :=
  RealNormed G s S A f m τ d ∧ CutComplete G d ∧ DensityLE G d M.K ∧
    MidpointLaw G d s.f P τ half

def BanachList (s : ScalarSystem M) (S A f m P half Y : M.obj) :=
  (∀ y, M.mem y Y → ∃ H : GroupCode M, ∃ τ d, y = recordAt H τ d ∧
    EligibleReal s S A f m P half H τ d) ∧
  (∀ (G : GroupCode M) σ b, EligibleReal s S A f m P half G σ b →
    ∃ H : GroupCode M, ∃ τ d i, M.mem (recordAt H τ d) Y ∧ LinearCopy G H S σ τ b d i)

theorem banach_list (cp : M.CountablePower M.K)
    (o : RealLine s S f m L) (ab : Magnitude M S s.R A) (small : M.AtMost s.R M.K)
    (ha : M.mem a s.R) (e : Exponent M s.Q s.R T U p s.f P) :
    ∃ Y, M.AtMost Y (M.power M.K) ∧ BanachList s S A f m P (M.ordered M.empty a) Y := by
  obtain ⟨Z,j,r⟩ := all_norms s.coeff e small ha
  obtain ⟨Y,v,k⟩ := signed_roster e.1 o.signed r
  refine ⟨Y,ZFCModel.trans v j,?_,?_⟩
  · intro y hy
    obtain ⟨H,σ,τ,d,rfl,⟨b,n,h,l⟩,c,t⟩ := (k _).mp hy
    refine ⟨H,τ,d,rfl,⟨n.abelian,n.norm,h,t.action,o.module_laws H n t,
      t.absolute H o.signed ab n.action n.norm n.homogeneous⟩,
      c,density_of_size H n.norm (sub_bound b),?_⟩
    intro x z hx hz
    unfold MidpointTest
    rw [t.pos _ _ ha (product_mem H hx hz),t.pos _ _ ha (product_mem H hx (inverse_mem H hz))]
    exact l _ _ hx hz
  rintro G θ d ⟨n,c,b,l⟩
  obtain ⟨σ,h,t⟩ := o.recover G ab n
  obtain ⟨H,ρ,u,i,z,bj,v⟩ := r.accept G cp ha h n.definite b (by
    intro x y hx hy
    have m := l _ _ hx hy
    unfold MidpointTest at m
    rw [t.pos _ _ ha (product_mem G hx hy),
      t.pos _ _ ha (product_mem G hx (inverse_mem G hy))] at m
    exact m)
  have ac := (r.read H).mp z
  obtain ⟨τ,w⟩ := signed_action H o.signed ac.2.1.action
  exact ⟨H,τ,u,i,(k _).mpr ⟨H,ρ,τ,u,rfl,ac,copy_complete G H bj v ac.2.1.norm c,w⟩,
    v.signed G H o.signed t w h.action⟩

end IU1796.History
