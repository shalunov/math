import JumpCofinality1794

/-! A preserved initial ordinal keeps all its old noninitial predecessors noninitial. Consequently the same first uncountable and finite successor alephs still enumerate the printed bound. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1637Cohen
variable {κ : Cardinal.{u+1}} {O : Obj.{u}} {k : Add κ → Obj.{u}}
  {v : Carrier κ → Obj.{u}} {w : Carrier ℵ₀ × Bool → Obj.{u}}
variable {Θ : Obj.{u}}

theorem CohenBits.next (c : CohenBits V K omegaCode H k v w)
    (p : Producer V C R g (regular (Add κ)) k) (hk : K ∈ V)
    (hd : D ∈ V) (ord : OrdinalDomain D) (ho : omegaCode ∈ D) (t : NextInitial V x D) :
    NextInitial (byNames V C g) x D := by
  refine ⟨t.1,c.preserve p hk hd ord ho t.2.1,fun y hy h n => ?_⟩
  exact t.2.2 _ hy h (fun z hz r => n z hz (p.old_bound r))

theorem CohenBits.aleph_omega (c : CohenBits V K omegaCode H k v w)
    (p : Producer V C R g (regular (Add κ)) k) (hk : K ∈ V) (a : AlephOmega V M Θ) :
    AlephOmega (byNames V C g) M Θ := by
  obtain ⟨m,i,b,t,z,q⟩ := a
  subst M
  have old := PSet.subset_iff.mp p.old
  have hv (n) := p.context.d.trans t.ground (t.inside n)
  have ord (n) := t.ordinal.element (t.inside n)
  have co (n) : omegaCode ∈ b n := by
    induction n with
    | zero => exact m.1
    | succ n ih => exact (ord _).trans (q n).1 ih
  obtain ⟨_,hf,l,r⟩ := t.coded
  exact ⟨c.next p hk (hv _) (ord _) m.1 m,c.preserve p hk t.ground t.ordinal
    (t.ordinal.trans (t.inside 0) m.1) i,b,
    ⟨old t.ground,t.ordinal,t.inside,t.limit,_,old hf,l,r⟩,rfl,
    fun n => c.next p hk (hv _) (ord _) (co _) (q n)⟩

theorem CohenBits.limit_aleph (c : CohenBits V K omegaCode H k v w)
    (p : Producer V C R g (regular (Add κ)) k) (a : LimitAleph V M K) (ho : omegaCode ∈ M) :
    LimitAleph (byNames V C g) M K := by
  have old := PSet.subset_iff.mp p.old
  obtain ⟨_,hf,u,r,l,t⟩ := a.path
  refine ⟨old a.ground,a.ordinal,c.preserve p a.ground a.ground a.ordinal
    (a.ordinal.trans a.index ho) a.initial,a.index,_,old hf,u,?_,l,t⟩
  intro x hx
  rw [r _ hx]
  apply and_congr_right
  intro sub
  refine ⟨fun i => ?_,fun i z hz r => i z hz (p.old_bound r)⟩
  rcases (a.ordinal.element hx).sub_or_mem omega_ord with le|m
  · have e : x.Equiv omegaCode := PSet.Mem.ext (fun _ => ⟨fun t => PSet.subset_iff.mp le t,
      fun t => PSet.subset_iff.mp sub t⟩)
    intro y hy r
    apply omega_initial (byNames V C g) y ((PSet.Mem.congr_right e).mp hy)
    simpa only [SetAtMost,PSet.Mem.congr_right e] using r
  · exact c.preserve p a.ground (p.context.d.trans a.ground hx) (a.ordinal.element hx) m i

end IU1794.Extension.Internal.Ordinary.Total
end
