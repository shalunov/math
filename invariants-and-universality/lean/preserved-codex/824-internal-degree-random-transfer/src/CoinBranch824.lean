import OpenTree824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
variable {U X : M.obj}
include h

theorem tree_injection (a : treeNodes M U X) : embeds M X M.omega := by
  obtain ⟨W,w⟩ := dictionary h
  obtain ⟨H,y⟩ := Game.finite_domain h
  let P := fun x j => ∃ k : O M, j = k.val ∧ Game.key h W x k
  obtain ⟨f,m,e⟩ := h.tabulate (D := X) (Y := M.omega) P (Game.keyF 3 2 0 4 5 6)
    (push W (push M.omega (push M.one fun _ => M.two))) (by
      intro x _ j t
      exact Game.key_ok h _ _ _ _ _ _ _ rfl rfl rfl) (by
      intro x u
      obtain ⟨n,nn,m⟩ := ((a x).mp u).1
      obtain ⟨k,g⟩ := Game.key_total h w y x ((y x).mpr ⟨⟨_,nn⟩,m⟩)
      exact ⟨_,k.property,⟨k,rfl,g⟩,fun _ ⟨j,r',z⟩ => r'.trans (congrArg Subtype.val (Game.key_single h z g))⟩)
  refine ⟨f,m,?_⟩
  intro x t b c r
  obtain ⟨i,l,g⟩ := e x b
  obtain ⟨j,p,s⟩ := e t c
  obtain rfl : i = j := Subtype.ext (l.symm.trans (r.trans p))
  exact Game.key_injective h g s

theorem tree_branch (a : treeNodes M U X) (b : smallOpen M U M.one) :
    ∃ F, M.Map F M.omega X ∧ ∀ i, nat M i → grows M (M.app F i) (M.app F (M.succ i)) := by
  obtain ⟨f,m,j⟩ := tree_injection h a
  obtain ⟨S,u⟩ := h.separation (someQ (cell 2 0 1)) (fun _ => f) M.omega
  have s (i) : M.mem i S ↔ ∃ x, M.atPair f x i := by
    rw [u,some_ok]
    simp only [cell_ok _ h,push]
    refine ⟨And.right,fun z => ⟨?_,z⟩⟩
    obtain ⟨x,t⟩ := z
    obtain ⟨p,rfl⟩ := h.fmap m t
    exact (m.2 _ p).1
  have sub : M.sub S M.omega := fun _ e => ((u _).mp e).1
  let q := someQ (someQ (someQ (someQ (both (ord 4 3 2)
      (both (cell 5 1 3) (both (cell 5 0 2) (both (subF 1 0) (neg (.eq 1 0)))))))))
  obtain ⟨E,t⟩ := h.separation q (fun _ => f) (M.power (M.power M.omega))
  have g (i k) (si : M.mem i S) (sk : M.mem k S) : M.atPair E i k ↔
      ∃ x y, M.atPair f x i ∧ M.atPair f y k ∧ grows M x y := by
    rw [Sets.atPair,t,and_iff_right (h.ordered_in (sub _ si) (sub _ sk))]
    simp only [q,some_ok,both_ok,ord_ok _ h,cell_ok _ h,subF,all_ok,imp_ok,mem_ok,neg_ok,eq_ok,push]
    constructor
    · rintro ⟨_,_,x,y,v,w⟩
      obtain ⟨rfl,rfl⟩ := h.ordered_inj v
      exact ⟨x,y,w⟩
    · exact fun ⟨x,y,w⟩ => ⟨_,_,x,y,rfl,w⟩
  have inS (x) (e : M.mem x X) := (s _).mpr ⟨x,(m.2 x e).2⟩
  obtain ⟨P,p,r⟩ := Path.branch_of_serial h (X := S) (E := E) (S := S) (fun _ => id) sub
    (h.ne_empty (inS _ (tree_start h b a))) (by
      intro i v
      obtain ⟨x,z⟩ := (s _).mp v
      obtain ⟨y,l,k⟩ := tree_serial h a (h.fmap m z).1
      exact ⟨_,inS _ l,(g _ _ v (inS _ l)).mpr ⟨x,y,z,(m.2 _ l).2,k⟩⟩)
  have inj (x y i) (b : M.atPair f x i) (c : M.atPair f y i) : x = y :=
    j _ _ (h.fmap m b).1 (h.fmap m c).1 ((h.fmap m b).2.trans (h.fmap m c).2.symm)
  obtain ⟨F,d,w⟩ := h.tabulate (D := M.omega) (Y := X) (fun i x => M.atPair f x (M.app P i))
    (someQ (both (cell 4 3 0) (cell 5 1 0))) (push P fun _ => f) (by
      intro i ni x z
      simp only [some_ok,both_ok,cell_ok _ h,push,h.cell_app p ni,exists_eq_left']) (by
      intro i ni
      obtain ⟨x,l⟩ := (s _).mp (p.2 _ ni).1
      exact ⟨x,(h.fmap m l).1,l,fun _ k => inj _ _ _ k l⟩)
  refine ⟨F,d,?_⟩
  intro i ni
  obtain ⟨x,y,l,v,e⟩ := (g _ _ (p.2 _ ni).1 (p.2 _ (h.succ_nat ni)).1).mp (r _ ni)
  rw [inj _ _ _ l (w _ ni),inj _ _ _ v (w _ (h.succ_nat ni))] at e
  exact e
end Brief824.Degree
