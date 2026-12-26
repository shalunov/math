import IU845Generators
namespace IU845.Join
universe u
variable {M : Type u} [L.Structure M]
variable {z w C c f g o Y q μ τ ρ n r p a b d x y v A B D' E' h i j k s t X F : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3500000
attribute [local instance] same
variable {β : Base M} {l m u' : Fr β}

theorem dyadic (Z : ZF M) (hw : Omega w)
    (pw : Power n p) (dw : d ∈ₘ w) (eq : Equinum p d)
    (ez : EmptySet z) (so : Succ z o) (vf : FractionValue w o d v) :
    IU844.Dyadic w n v := by
  let β : Base M := ⟨Z,w,hw⟩
  have o1 : (1 : N β).val = o := by
    have h := N.succ (0 : N β)
    have e : (0 : N β).val = z := Z.emptyEq N.zero ez
    have s : Succ z (1 : N β).val := e ▸ (show Succ (0 : N β).val (1 : N β).val from h)
    exact Z.succEq s so
  have om (b : N β) : Mul w o b.val b.val := by
    have h := N.times (1 : N β) b
    rw [one_mul,o1] at h
    exact h
  have positive : (0 : N β) < ⟨d,dw⟩ := by
    obtain ⟨f,hf,_⟩ := eq
    obtain ⟨y,zy⟩ := Graph.get hf ((pw z).mpr fun k h => (ez k h).elim)
    have yd := (Graph.pair hf zy).2
    refine lt_of_le_of_ne (N.nn _) (fun e => ?_)
    exact (show EmptySet d from (show (0 : N β).val = d from congrArg N.val e) ▸
      (N.zero (b := β))) y yd
  refine ⟨d,dw,⟨p,pw,equip.mp (eq.sym Z)⟩,?_⟩
  intro r
  refine (vf r).trans ?_
  constructor
  · rintro ⟨⟨a,b,aw,bw,ab,opr⟩,i,j,op',u,t,au,ot,ut⟩
    obtain ⟨rfl,rfl⟩ := opInj opr op'
    have tb := ot.unique Z hw (om ⟨b,bw⟩)
    exact ⟨a,b,u,⟨aw,bw,⟨a,ab⟩,opr⟩,au.1,(mul Z au.1).mp au,
      (show t = b from tb) ▸ ut⟩
  · rintro ⟨a,b,u,⟨aw,bw,_,opr⟩,uw,au,ub⟩
    have mu := (mul Z uw).mpr au
    have le : (⟨a,aw⟩ : N β) ≤ ⟨u,uw⟩ := by
      have ee := mu.unique Z hw (N.times (⟨a,aw⟩ : N β) ⟨d,dw⟩)
      have he : (⟨u,uw⟩ : N β) = ⟨a,aw⟩ * ⟨d,dw⟩ := N.ext ee
      rw [he]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (show (1 : N β) ≤ ⟨d,dw⟩ from N.sl positive) (N.nn (⟨a,aw⟩ : N β))
    have ab : (⟨a,aw⟩ : N β) < ⟨b,bw⟩ := le.trans_lt ub
    exact ⟨⟨a,b,aw,bw,ab,opr⟩,a,b,opr,u,b,mu,om ⟨b,bw⟩,ub⟩

theorem fairCyl (Z : ZF M) (hw : Omega w) (fair : Fair w C o μ)
    (nw : n ∈ₘ w) (rc : r ∈ₘ C) (cb : Cylinder C n r B) :
    ∃ v, At μ B v ∧ IU844.Dyadic w n v := by
  obtain ⟨p,d,i,z,v,pw,dw,eq,ez,so,vf,h⟩ := fair.2 n nw
  exact ⟨v,h r B rc cb,dyadic Z hw pw dw eq ez so vf⟩
end IU845.Join
