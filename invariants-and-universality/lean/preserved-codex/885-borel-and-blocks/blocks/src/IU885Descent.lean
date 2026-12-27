import IU885Successive

/-! Quotient descent for the continuous lift, plus a telescoping upper
bound for the unconditional errors along the actual sequence of blocks. -/
namespace InvariantsUniversality.Internal884.Q885
open ZF InvariantsUniversality.Internal884.Bind Transfer
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {Q W p ρ g L S C F R i m n A G H : M}

def LiftsOn (p G H : M) := ∀ x y q r, edge p x q → edge G x y → edge p y r → edge H q r
def OutputClass (p G q r : M) := ∃ x y, edge p x q ∧ edge G x y ∧ edge p y r

theorem QuotientProjection.descend (j : QuotientProjection Q p)
    (d : MapOn G (power ωₘ) (power ωₘ))
    (e : ∀ x y r s, edge G x r → edge G y s → EZero x y → EZero r s) :
    ∃ H, MapOn H Q Q ∧ LiftsOn p G H := by
  obtain ⟨H,t,k⟩ := graph_of (a:=Q) (b:=Q) (OutputClass p G) (by iu884_formula)
    (by
      intro q b
      obtain ⟨x,r⟩ := (j.2.2 q b).1
      obtain ⟨y,s⟩ := d.2.1 x (j.1.val r).1
      obtain ⟨v,u⟩ := j.1.2.1 y (d.val s).2
      exact ⟨v,(j.1.val u).2,x,y,r,s,u⟩)
    (by
      rintro q b a r ⟨x,y,v,w,z⟩ ⟨x',y',v',w',z'⟩
      have l := ((j.2.2 _ b).2.1 x').mp v'
      have u := (((j.2.1 x q).mp v).2 _).mp l
      have h := e _ _ _ _ w w' u.2
      have s := (((j.2.1 _ _).mp z).2 y').mpr ⟨power_spec.mp (d.val w').2,h⟩
      exact j.1.2.2 _ _ _ (((j.2.2 a (j.1.val z).2).2.1 y').mpr s) z')
  exact ⟨H,t,fun _ _ _ _ v w z => (k _ _).mpr ⟨(j.1.val v).2,_,_,v,w,z⟩⟩

namespace Error
open IU822Internal.Fair
noncomputable section
def partialCost (a : Amount M) : Price M := IU822Internal.Fair.Q.spent (half M).pos a

theorem increasing (a b : Amount M) (h : a ≤ b) : partialCost a ≤ partialCost b := by
  let d := (half M).b
  change a * (d * b.next) ≤ b * (d * a.next)
  simp only [←b.succ_one,←a.succ_one,mul_add,mul_one]
  have e : a * (d * b) = b * (d * a) := by ac_rfl
  rw [e]
  exact add_le_add_right (mul_le_mul_of_nonneg_right h d.nonneg) _

theorem step (a b : Amount M) (h : a.val ∈ₘ b.val) :
    partialCost a + charge a ≤ partialCost b ∧ partialCost b ≤ half M := by
  have k : a.next ≤ b := le_of_not_gt fun t => by
    rcases (a.is_next _).mp t with v|v
    · exact mem_irrefl _ (nat_trans _ (nat822.mp a.ok) _ v _ h)
    · exact mem_irrefl _ ((show b.val = a.val from v) ▸ h)
  exact ⟨(IU822Internal.Fair.Q.spent_step _ a).trans (increasing _ _ k),IU822Internal.Fair.Q.spent_le _ b⟩
end
end Error

def MarginalBlocks (ρ R F : M) := ∀ i A, edge R i A →
  ∃ (a b : Amount M) (B x y : M), edge F i a.val ∧ edge F (succ i) b.val ∧ a.val ∈ₘ b.val ∧
    IU845.Diff (power ωₘ) A B ∧ OpenBits ωₘ A ∧ OpenBits ωₘ B ∧
    edge ρ A x ∧ edge ρ B y ∧ code (half M) ∈ₘ x ∧ ¬code (half M+charge a) ∈ₘ x ∧
    ¬code (half M) ∈ₘ y ∧ Error.partialCost a + charge a ≤ Error.partialCost b ∧
    Error.partialCost b ≤ half M

theorem Successive.marginals (r : Successive g ρ F R) (u : WordIndex L g)
    (h : RepresentativeLaw Q p W ρ) : MarginalBlocks ρ R F := by
  intro i A e
  obtain ⟨m,n,j,k,_,l,w⟩ := r.2.2.2 _ _ e
  let a : Amount M := ⟨m,nat822.mpr (r.1.val j).2⟩
  let b : Amount M := ⟨n,nat822.mpr (r.1.val k).2⟩
  obtain ⟨B,x,y,d,t,o,v,s,i',m',n'⟩ := h.chosen_bounds u a w
  exact ⟨a,b,B,x,y,j,k,l,d,t,o,v,s,i',m',n',Error.step a b l⟩
end InvariantsUniversality.Internal884.Q885
