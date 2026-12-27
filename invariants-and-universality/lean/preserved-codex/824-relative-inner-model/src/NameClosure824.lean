import NameUnique824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {p i x y t k n C D : M.obj}
def adjoin (M : Sets.{u}) (x y : M.obj) := M.sUnion (M.pair x (M.singleton y))
theorem recipe_up (g : M.sub C D) (e : recipe M p C n i t) : recipe M p D n i t := by
  rcases e with b|⟨k,j,a,b,x,y,v,q,⟨l,r,m⟩,⟨w,u,z⟩,f⟩
  · exact .inl b
  · exact .inr ⟨k,j,a,b,x,y,v,q,⟨l,r,g _ m⟩,⟨w,u,g _ z⟩,f⟩

include h
theorem add_name (g : records M p D) (nn : nat M n) (o : M.Ordinal i)
    (e : recipe M p D n i t) : denotes M p i t := by
  let B := adjoin M D (node M n i t)
  have l : M.sub D B := fun _ u => (h.add_iff ..).mpr (.inl u)
  refine ⟨B,n,?_,(h.add_iff ..).mpr (.inr rfl)⟩
  intro a b c r
  rcases (h.add_iff ..).mp r with y|z
  · obtain ⟨a,b,c⟩ := g a b c y
    exact ⟨a,b,recipe_up l c⟩
  · obtain ⟨rfl,rfl,rfl⟩ := node_inj h z
    exact ⟨nn,o,recipe_up l e⟩

theorem ordinal_name (p : M.obj) (o : M.Ordinal x) : named M p x := by
  obtain ⟨i,k⟩ := pack_exists h (ZF.downward h.omega_ord h.zero_nat) o
  exact ⟨i,add_name h (D := M.empty) (fun _ _ _ v => False.elim (h.empty_spec _ v))
    h.zero_nat (pack_ord k) (.inl ⟨o,k⟩)⟩

theorem composite (ok : M.Ordinal k) (a : named M p x) (b : named M p y)
    (e : action M p k x y t) : named M p t := by
  obtain ⟨i,C,l,v,u⟩ := a
  obtain ⟨j,D,m,w,z⟩ := b
  obtain ⟨nl,oi,_⟩ := v _ _ _ u
  obtain ⟨nm,oj,_⟩ := w _ _ _ z
  obtain ⟨d,f⟩ := pack_exists h oi oj
  obtain ⟨r,g⟩ := pack_exists h ok (pack_ord f)
  let B := cup M C D
  have c : M.sub C B := fun _ t => (cup_ok h ..).mpr (.inl t)
  have s : M.sub D B := fun _ t => (cup_ok h ..).mpr (.inr t)
  have q : records M p B := by
    intro l a b t
    rcases (cup_ok h ..).mp t with t|t
    · obtain ⟨a,b,e⟩ := v l a b t
      exact ⟨a,b,recipe_up c e⟩
    · obtain ⟨a,b,e⟩ := w l a b t
      exact ⟨a,b,recipe_up s e⟩
  obtain ⟨n,nn,r1,r2⟩ : ∃ n, nat M n ∧ M.mem l n ∧ M.mem m n := by
    rcases h.omega_ord.2.2 _ _ nl nm with rfl|t|t
    · exact ⟨_,h.succ_nat nl,(h.succ_iff ..).mpr (.inl rfl),(h.succ_iff ..).mpr (.inl rfl)⟩
    · exact ⟨_,h.succ_nat nm,(h.succ_iff ..).mpr (.inr t),(h.succ_iff ..).mpr (.inl rfl)⟩
    · exact ⟨_,h.succ_nat nl,(h.succ_iff ..).mpr (.inl rfl),(h.succ_iff ..).mpr (.inr t)⟩
  exact ⟨_,add_name h q nn (pack_ord g)
    (.inr ⟨_,_,_,_,x,y,g,f,⟨l,r1,c _ u⟩,⟨m,r2,s _ z⟩,e⟩)⟩

theorem nat_name (p : M.obj) (e : nat M x) : named M p x := ordinal_name h p (ZF.downward h.omega_ord e)
theorem ordered_name (a : named M p x) (b : named M p y) : named M p (M.ordered x y) :=
  composite h (ZF.downward h.omega_ord (number_nat h 1)) a b (.inl ⟨rfl,rfl⟩)
theorem adjoin_name (a : named M p x) (b : named M p y) : named M p (adjoin M x y) :=
  composite h (ZF.downward h.omega_ord (number_nat h 2)) a b (.inr (.inl ⟨rfl,h.add_iff x y⟩))
end Brief824.Relative
