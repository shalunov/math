import IU13BWExtract
import IU13BDomClub

/-! The critical point of a strongness witness for the marked predicate
belongs to the specified club and lies above the given bound. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
universe u
variable {M : ZFCModel.{u}} {δ θ H V A B C X N j κ l β x y z : M.obj}

def StrongBelow (M : ZFCModel.{u}) (δ A κ : M.obj) :=
  ∀ l, M.mem κ l → M.mem l δ → Strength M δ A κ l

theorem next_ordinal (d : M.Ordinal δ) : M.Ordinal (M.succ δ) := by
  refine ⟨fun _ p _ q => below_top (below_le d p q),fun _ p => (ordinal_le d p).1,?_⟩
  intro x y hx hy
  rcases (M.mem_succ _ _).mp hx with a|rfl <;> rcases (M.mem_succ _ _).mp hy with b|rfl
  · exact d.2.2 _ _ a b
  · exact .inr (.inl a)
  · exact .inr (.inr b)
  · exact .inl rfl

theorem Marked.hit (enc : Marked M δ A B C β)
    (i : Inaccessible M δ) (c : clubAt M δ C)
    (d : M.mem β δ) (k : M.mem κ δ) (w : M.mem M.omega κ)
    (s : StrongBelow M δ B κ) :
    M.mem β κ ∧ M.mem κ C := by
  have o := i.1.1
  obtain ⟨a,ha,ba,ka⟩ := Dom.above_both i d k
  obtain ⟨y,yc,ay⟩ := c.2.1 a ha
  have yd := c.1 _ yc
  obtain ⟨l,ld,yl⟩ := larger ⟨i.1,.inr i.2.1⟩ yd
  have ky := o.2.1 _ yd _ ay _ ka
  have by' := o.2.1 _ yd _ ay _ ba
  obtain ⟨H,N,j,v,n,e,b,m,fix,p,sub,r⟩ :=
    s _ (o.2.1 _ ld _ yl _ ky) ld _ (next_ordinal o) (at_top _ _)
  have ly := v.ordinals (next_ordinal o) (below_top (below_top ld)) y yl
  have yj := e.map_trans n m (o.2.1 _ k) _ p _ yl
  have yb := (r _ ly).mp ((enc.1 _ yd).mpr ⟨yc,by'⟩)
  have cof (x) (hx : M.mem x κ) : ∃ z, M.mem z C ∧ M.mem z κ ∧ M.mem x z ∧ M.mem β z := by
    have xm := v.trans (next_ordinal o) (at_top _ _) _ m x hx
    obtain ⟨z,zb,zk,xz⟩ := e.reflect_between xm b m (fix _ hx)
      (sub y ly) (o.2.1 _ yd _ ky _ hx) yj yb
    obtain ⟨zc,bz⟩ := (enc.1 z (o.1 _ k _ zk)).mp zb
    exact ⟨z,zc,zk,xz,bz⟩
  obtain ⟨_,_,zk,_,bz⟩ := cof _ w
  refine ⟨o.2.1 _ k _ zk _ bz,c.2.2 _ k ⟨⟨_,w⟩,?_⟩⟩
  intro x hx
  obtain ⟨z,a₁,a₂,a₃,_⟩ := cof x hx
  exact ⟨z,a₁,a₂,a₃⟩

end IU13B1.Large
