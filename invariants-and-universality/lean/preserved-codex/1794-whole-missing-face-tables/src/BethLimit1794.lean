import LimitOrdinal1794

/-! Define the printed theta by the old sequence of actual finite power cardinals. Its strict bound is a consequence of the ground cofinality assumption. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {Θ : Obj.{u}}

structure OldSequence (V Θ : Obj.{u}) (b : ℕ → Obj.{u}) : Prop where
  ground : Θ ∈ V
  ordinal : OrdinalDomain Θ
  inside : ∀ n, b n ∈ Θ
  limit : ∀ x ∈ Θ, ∃ n, x ∈ b n
  coded : ∃ F ∈ V, SetFunction omegaCode Θ F ∧ ∀ n, pairSet (tick n) (b n) ∈ F

def BethOmega (V M Θ : Obj.{u}) :=
  ∃ b : ℕ → Obj.{u}, OldSequence V Θ b ∧ b 0 = M ∧
    ∀ n, IsPowerOrdinal V (b n) (b (n+1))

theorem BethOmega.bound (h : BethOmega V M Θ) (d : Ground V) (s : SingularData V K M)
    (co : ¬Cofinal V omegaCode K) : Θ ∈ K := by
  obtain ⟨b,t,z,r⟩ := h
  have inside (n) : b n ∈ K := by
    induction n with
    | zero => exact z.symm ▸ s.short
    | succ n ih =>
      exact d.below_limit s ih (d.trans t.ground (t.inside _))
        (t.ordinal.element (t.inside _)) (r n)
  obtain ⟨F,hf,fn,m⟩ := t.coded
  have edge (x y) (p : pairSet x y ∈ F) : y ∈ K := by
    obtain ⟨_,hx,_,hy,e⟩ := fn.1 _ p
    obtain ⟨n,u⟩ := (ticks _).mp ((PSet.Mem.congr_left (groundPair_inj e).1).mpr hx)
    have eq := (fn.2 _ (tick_in n)).2 _ (fn_output fn p) _ (t.inside n)
      ((PSet.Mem.congr_left (pairSet_congr u (.refl _))).mp p) (m n)
    exact (PSet.Mem.congr_left eq).mpr (inside n)
  have f : SetFunction omegaCode K F := by
    refine ⟨?_,fun x hx => ⟨?_,?_⟩⟩
    · intro y hy
      obtain ⟨_,a,_,_,e⟩ := fn.1 _ hy
      exact ⟨_,a,_,edge _ _ ((PSet.Mem.congr_left e).mp hy),e⟩
    · obtain ⟨_,_,p⟩ := (fn.2 _ hx).1
      exact ⟨_,edge _ _ p,p⟩
    · exact fun _ _ _ _ a b => (fn.2 _ hx).2 _ (fn_output fn a) _ (fn_output fn b) a b
  obtain ⟨i,hi,u⟩ := s.bounded co hf f
  rcases s.ordinal.sub_or_mem t.ordinal with e|e
  · obtain ⟨n,p⟩ := t.limit _ (PSet.subset_iff.mp e hi)
    obtain ⟨_,_,_,hj,a⟩ := u _ (m n)
    have bi := (PSet.Mem.congr_left (groundPair_inj a).2).mpr hj
    exact (PSet.mem_wf.irrefl.irrefl i ((s.ordinal.element hi).trans bi p)).elim
  · exact e

theorem BethOmega.properties (h : BethOmega V M Θ) (d : Ground V) :
    Θ ∈ V ∧ OrdinalDomain Θ ∧ M ∈ Θ ∧ StrongLimitCode V Θ := by
  obtain ⟨b,t,rfl,r⟩ := h
  refine ⟨t.ground,t.ordinal,t.inside _,fun x hx => ?_⟩
  obtain ⟨n,xn⟩ := t.limit _ hx
  obtain ⟨_,_,hs,p,_,hf,fn,sur,_⟩ := r n
  have xv := d.trans t.ground hx
  have nv := d.trans t.ground (t.inside n)
  obtain ⟨_,hu,u⟩ := d.power xv
  have sub := d.inclusion xv nv (PSet.subset_iff.mpr fun _ h =>
    (t.ordinal.element (t.inside n)).trans xn h)
  exact ⟨_,hu,u,_,t.inside (n+1),d.compose hu hs (d.trans t.ground (t.inside _))
    (d.power_le nv xv hs hu p u sub) ⟨_,hf,fun _ h => (fn.2 _ h).2,sur⟩⟩

end IU1794.Extension.Internal.Ordinary.Total
end
