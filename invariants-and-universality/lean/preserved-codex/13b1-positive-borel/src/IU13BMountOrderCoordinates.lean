import IU13BMountOrderInjection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace Capacity
open Calculus
variable {b c f h k m v' a' s' t' i' j' : M.obj}

structure Axes (M : ZFCModel.{0}) (P ρ V d f g : M.obj) : Prop where
  dp : M.mem d P
  fp : M.mem f P
  gp : M.mem g P
  high : M.Map d V ρ
  left : M.Map f V ρ
  right : M.Map g V ρ
  read : ∀ x, M.mem x V → x = M.ordered (M.app f x) (M.app g x)
  bound : ∀ x, M.mem x V → (M.app f x = M.app d x ∨ M.mem (M.app f x) (M.app d x)) ∧
    (M.app g x = M.app d x ∨ M.mem (M.app g x) (M.app d x))

theorem axes (p : Local M P) (o : M.Ordinal ρ) (rp : M.mem ρ P)
    (vp : M.mem V P) (c : M.Product ρ ρ V) : ∃ d f g, Axes M P ρ V d f g := by
  have l : AdmittedTest M (fun X _ x a => ∃ b, M.mem b X ∧ OrderedIn M X x a b) :=
    (ordered_test M 4 5 0 (by decide) (by decide) (by decide)).some 0
  have r : AdmittedTest M (fun X _ x b => ∃ a, M.mem a X ∧ OrderedIn M X x a b) :=
    (ordered_test M 4 0 5 (by decide) (by decide) (by decide)).some 0
  obtain ⟨f,fp,mf,u⟩ := p.choice _ l _ vp _ rp _ rp (by
    intro x xv
    obtain ⟨a,b,h,k,e⟩ := (c _).mp xv
    exact ⟨_,h,_,p.trans _ rp _ k,(ordered_in_iff p.trans (p.trans _ vp _ xv)
      (p.trans _ rp _ h) (p.trans _ rp _ k)).mpr e⟩)
  obtain ⟨g,gp,mg,w⟩ := p.choice _ r _ vp _ rp _ rp (by
    intro x xv
    obtain ⟨a,b,h,k,e⟩ := (c _).mp xv
    exact ⟨_,k,_,p.trans _ rp _ h,(ordered_in_iff p.trans (p.trans _ vp _ xv)
      (p.trans _ rp _ h) (p.trans _ rp _ k)).mpr e⟩)
  have t : AdmittedTest M (fun X _ x z => ∃ a, M.mem a X ∧ ∃ b, M.mem b X ∧
      OrderedIn M X x a b ∧ (a = z ∨ M.mem a z) ∧ (b = z ∨ M.mem b z)) :=
    (((ordered_test M 4 0 1 (by decide) (by decide) (by decide)).and
      (((equal M 0 5).or (member M 0 5)).and ((equal M 1 5).or (member M 1 5)))).some 1).some 0
  obtain ⟨d,dp,md,v⟩ := p.choice _ t _ vp _ rp _ rp (by
    intro x xv
    obtain ⟨a,b,h,k,e⟩ := (c _).mp xv
    have ap := p.trans _ rp _ h
    have bp := p.trans _ rp _ k
    have q := (ordered_in_iff p.trans (p.trans _ vp _ xv) ap bp).mpr e
    rcases o.2.2 _ _ h k with m|m|m
    · exact ⟨_,k,_,ap,_,bp,q,.inl m,.inl rfl⟩
    · exact ⟨_,k,_,ap,_,bp,q,.inr m,.inl rfl⟩
    exact ⟨_,h,_,ap,_,bp,q,.inl rfl,.inr m⟩)
  have read x (xv : M.mem x V) : x = M.ordered (M.app f x) (M.app g x) := by
    obtain ⟨_,a,b⟩ := u _ xv
    obtain ⟨_,i,j⟩ := w _ xv
    have xp := p.trans _ vp _ xv
    have q := (ordered_in_iff p.trans xp (p.trans _ rp _ (mf.2 _ xv).1) a).mp b
    have t' := (ordered_in_iff p.trans xp i (p.trans _ rp _ (mg.2 _ xv).1)).mp j
    exact (ordered_inj (M := M) (q.symm.trans t')).2 ▸ q
  refine ⟨_,_,_,dp,fp,gp,md,mf,mg,read,?_⟩
  intro x xv
  obtain ⟨_,a,_,b,m,i,j⟩ := v _ xv
  have q := (ordered_in_iff p.trans (p.trans _ vp _ xv) a b).mp m
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((read _ xv).symm.trans q)
  exact ⟨i,j⟩
end Capacity
end IU13B1.Neeman
