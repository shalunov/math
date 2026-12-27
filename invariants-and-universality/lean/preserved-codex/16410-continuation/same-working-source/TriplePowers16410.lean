import TripleGraph16410
import PrimeDouble16410
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410.Vec
open ZFCModel Modulus
universe u
variable {M : ZFCModel.{u}} {P : Modulus M} {θ : M.obj} {E : Axes P θ}

theorem lin_times {y : Dual P θ} (h : linear y) (x : Vec P θ) (n : M.N) :
    y.atI (scale n x).code=times n (y.atI x.code) := by
  refine N.ind (P := fun i => y.atI (scale i x).code=times i (y.atI x.code)) (by vec16410) ?_ ?_ n
  · rw [scale0,lin_zero h,tzero]
  · intro i ih
    rw [scaleS,h _ _,ih,tstep]

namespace Realizes
variable (J : Realizes E)
def powered (a : Triple E) (i k : M.N) : Triple E :=
  ⟨scale i a.x,scale i a.y,times i a.z+times k (a.y.atI a.x.code),
    E.L.scale_mem a.hx i,E.R.scale_mem a.hy i⟩
theorem start (a : Triple E) : powered a 0 0=1 := by
  apply Triple.ext
  · exact scale0 _
  · exact scale0 _
  · change times 0 a.z+times 0 _=0
    rw [tzero,tzero,zero_add]

theorem recurrence (a : Triple E) (i k : M.N) :
    powered a i.next (k+i) = powered a i k * a := by
  apply Triple.ext
  · exact scaleS _ _
  · exact scaleS _ _
  · change times i.next a.z+times (k+i) (a.y.atI a.x.code) =
      times i a.z + times k (a.y.atI a.x.code) + a.z + a.y.atI (scale i a.x).code
    rw [lin_times (E.lin _ a.hy),tstep,tplus]
    ac_rfl

theorem powers (a : Triple E) : ∃ w, M.Map w M.omega J.G.carrier ∧
    M.ev w M.empty = J.G.id ∧
    (∀ i : M.N, M.ev w i.next.val = J.G.prod (M.ev w i.val) a.code) ∧
    ∀ n : M.N, ∃ k : M.N, k+k+n=n*n ∧ M.ev w n.val=(powered a n k).code := by
  obtain ⟨D,d,m⟩ := J.G.binary
  obtain ⟨f,h,e⟩ := M.func J.G.carrier J.G.carrier
    (fun x => M.ev J.G.mul (M.ordered x a.code)) (by ev16410)
    (fun x u => ev_mem m ((d _).mpr ⟨x,_,u,J.carrier.on a,rfl⟩))
  obtain ⟨w,v,r⟩ := M.iterate h J.G.unit_mem
  have zero := (ev_map v M.laws.infinity.1.1).trans (map_at v r.1)
  have step (i : M.N) : M.ev w i.next.val=J.G.prod (M.ev w i.val) a.code := by
    rw [ev_map v i.next.nat,ev_map v i.nat]
    have p := (v.2 _ i.nat).1
    exact (M.run_eval h v r _ i.nat).trans (((ev_map h p).symm.trans (e _ p)).trans
      (ev_map m ((d _).mpr ⟨_,_,p,J.carrier.on _,rfl⟩)))
  refine ⟨w,v,zero,step,?_⟩
  refine N.ind (P := fun n => ∃ k : M.N, k+k+n=n*n ∧
    M.ev w n.val=(powered a n k).code) ?_ ?_ ?_
  · change DP _ (fun x => ∃ k : M.N, k+k+N.read M x=N.read M x*N.read M x ∧
      M.ev w (N.read M x).val=encode (scale (N.read M x) a.x) (scale (N.read M x) a.y)
        (times (N.read M x) a.z + times k (a.y.atI a.x.code)))
    unfold encode
    vec16410
  · exact ⟨0,by rw [zero_add,zero_add,zero_mul],by rw [start]; exact zero.trans J.unit⟩
  · rintro i ⟨k,q,t⟩
    refine ⟨k+i,?_,by rw [step,t,J.mul,recurrence]⟩
    rw [N.step]
    calc
      _ = (k+k+i)+i+i+1 := by ring
      _ = _ := by rw [q]; ring

theorem power_of (a : Triple E) (n : M.N)
    (kill : ∀ k, k+k+n=n*n → powered a n k=1) : J.G.powerOne a.code n.val := by
  obtain ⟨w,v,z,l,b⟩ := J.powers a
  obtain ⟨k,t,q⟩ := b n
  have sub := M.omega_ord.1 _ n.next.nat
  obtain ⟨f,m,e⟩ := M.func n.next.val J.G.carrier (M.ev w) (by ev16410)
    (fun _ u => ev_mem v (sub _ u))
  have at' (i : M.N) (u : i ≤ n) : M.app f i.val=M.ev w i.val :=
    (ev_map m (N.lt_next_iff.mpr u)).symm.trans (e _ (N.lt_next_iff.mpr u))
  refine ⟨f,m,(at' 0 n.nonneg).trans z,?_,(at' n le_rfl).trans ?_⟩
  · intro j u
    let i := N.mk j (M.omega_ord.1 _ n.nat _ u)
    have lt : i<n := u
    exact (at' i.next (N.next_le_iff.mpr lt)).trans ((l i).trans
      (congrArg (fun z => J.G.prod z a.code) (at' i lt.le).symm))
  · rw [q,kill k t,J.unit]

theorem unit_power (r : P.R) : J.G.powerOne (Triple.center E r).code P.p.val := by
  apply J.power_of
  intro k _
  apply Triple.ext
  · exact scaleP _
  · exact scaleP _
  · change times P.p r + times k ((0 : Dual P θ).atI (0 : Vec P θ).code)=0
    rw [zero_at (0 : Vec P θ).valid,tperiod,zero_add]
    change P.red (k*0)=0
    rw [mul_zero,red0]

theorem exponent (hp : Prime M P.p.val) (a : Triple E) :
    (P.p.val = M.two → J.G.powerOne a.code (M.succ (M.succ M.two))) ∧
    (P.p.val ≠ M.two → J.G.powerOne a.code P.p.val) := by
  constructor
  · intro e
    have eq : P.p=(1 : M.N).next := N.ext e
    let n := (1 : M.N).next.next.next
    have val : n=P.p+P.p := by unfold n; rw [eq,N.step,N.step,N.step]; ring
    have vanish {A} (v : Vec P A) : scale n v=0 := by
      apply Vec.ext
      intro i h
      rw [scale_at _ _ h,val,tplus,tperiod,zero_add,zero_at h]
    apply J.power_of a n
    intro k w
    have sum : k+k = (P.p+P.p+P.p)+(P.p+P.p+P.p) := by
      apply add_right_cancel (b := n)
      rw [w,val,eq,N.step]
      ring
    have m : k=P.p+P.p+P.p := by
      rcases lt_trichotomy k (P.p+P.p+P.p) with h|h|h
      · exact (add_lt_add h h).ne sum |>.elim
      · exact h
      · exact (add_lt_add h h).ne sum.symm |>.elim
    apply Triple.ext
    · exact vanish a.x
    · exact vanish a.y
    · change times n a.z+times k _=0
      rw [val,m,tplus,tplus,tplus,tperiod,tperiod,zero_add,zero_add,zero_add]
  · intro e
    apply J.power_of a P.p
    intro k w
    apply Triple.ext
    · exact scaleP _
    · exact scaleP _
    · change times P.p a.z+times k _=0
      rw [tperiod,tri_vanish hp e w,zero_add]
end Realizes
end IU16410.Vec
