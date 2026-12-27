import IU13BWHit

/-! Simultaneous strength for a prescribed predicate and membership in
an arbitrary internal club, on the unchanged membership carrier. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
universe u
variable {M : ZFCModel.{u}} {δ θ H V A B C X N j κ l β x y z : M.obj}

theorem Marked.recover (enc : Marked M δ A B C β)
    (i : M.InfiniteCard δ) (v : levels M δ V) (a : M.sub A (M.app V δ))
    (k : M.mem κ δ) (s : StrongBelow M δ B κ) : StrongBelow M δ A κ := by
  intro l kl ld θ o d
  obtain ⟨u,ud,lu⟩ := larger i ld
  obtain ⟨w,wd,uw⟩ := larger i ud
  have lw := i.1.1.2.1 _ wd _ uw _ lu
  obtain ⟨H,N,j,t,n,e,b,m,fix,p,sub,r⟩ :=
    s _ (i.1.1.2.1 _ wd _ lw _ kl) wd _ o d
  have a' := t.lift_subset v o d a
  have wt := below_top (o.1 _ d _ wd)
  refine ⟨H,N,j,t,n,e,a',m,fix,e.map_trans n m (i.1.1.2.1 _ k) _ p _ lw,
    fun _ z => sub _ (t.mono o wt lw _ z),?_⟩
  intro x hx
  have big : M.mem (tag M x) (M.app H w) :=
    t.singleton wt uw (t.singleton (below_top (o.1 _ d _ ud)) lu hx)
  exact (enc.2 x).symm.trans ((r _ big).trans
    (e.read_tag (t.trans o (at_top _ _)) n a' b enc.2 (sub _ big)))

theorem Woodin.on_club (h : Woodin M δ) (v : levels M δ V)
    (a : M.sub A (M.app V δ)) (c : clubAt M δ C) (d : M.mem β δ) :
    ∃ κ, M.mem κ δ ∧ M.Card κ ∧ M.mem M.omega κ ∧ M.mem β κ ∧ M.mem κ C ∧
      StrongBelow M δ A κ := by
  obtain ⟨i,H,t,q⟩ := h
  have inf : M.InfiniteCard δ := ⟨i.1,.inr i.2.1⟩
  obtain ⟨B,b,enc⟩ := mark v inf a c.1 β
  rw [← t.agree v i.1.1 (at_top _ _) (at_top _ _)] at b
  obtain ⟨κ,k,r,w,s⟩ := q B b
  obtain ⟨p,u⟩ := enc.hit i c d k w s
  exact ⟨κ,k,r,w,p,u,enc.recover inf v a k s⟩

end IU13B1.Large
