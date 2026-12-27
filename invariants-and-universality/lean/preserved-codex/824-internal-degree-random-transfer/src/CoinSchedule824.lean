import CoinCoverChoice824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
variable {A q k K H : M.obj}
include h
theorem cover_table (a : events M A) (cq : code M q) (e : budget M k K)
    (s : ∀ i, nat M i → aeLe M (event M (M.app A i)) (event M q))
    (d : ∀ D, ∃ E, wellOrder M D E) :
    ∃ F D, M.Map F M.omega D ∧ ∀ i, nat M i → allowance M K A q i (M.app F i) := by
  obtain ⟨H,t⟩ := Game.finite_domain h
  let D := M.power H
  let v := push M.omega (push M.empty (push M.one (push M.two (push K (push A (push q fun _ => D))))))
  obtain ⟨G,g⟩ := h.separation (someQ (someQ (both (ord 2 1 0)
    (allowF 3 4 5 6 7 8 9 1 0)))) v (prodBound M M.omega D)
  have r (i) (ni : nat M i) (U) (u : M.mem U D) :
      M.atPair G i U ↔ allowance M K A q i U := by
    rw [Sets.atPair,g,and_iff_right (bounded_pair h ni u)]
    simp only [some_ok,both_ok,ord_ok _ h,push]
    have l := allow_ok h (push U (push i (push (M.ordered i U) v))) 3 4 5 6 7 8 9 1 0
      rfl rfl rfl rfl e.1 a cq ni
    constructor
    · rintro ⟨_,_,z,b⟩
      obtain ⟨rfl,rfl⟩ := h.ordered_inj z
      exact l.mp b
    · exact fun b => ⟨i,U,rfl,l.mpr b⟩
  obtain ⟨E,w,y,_⟩ := d D
  let P := fun i U => M.mem U D ∧ M.atPair G i U ∧
    ∀ V, M.mem V D → M.atPair G i V → ¬M.atPair E U V
  obtain ⟨F,m,o⟩ := h.tabulate (D := M.omega) (Y := D) P
    (both (.mem 0 3) (both (cell 4 2 0)
      (.all (.imp (.mem 0 4) (.imp (cell 5 3 0) (neg (cell 6 1 0)))))))
    (push D (push G fun _ => E)) (by
      intro i _ U _
      simp only [both_ok,mem_ok,cell_ok _ h,all_ok,imp_ok,neg_ok,push,P]) (by
      intro i ni
      obtain ⟨U,u,l⟩ := s i ni _ (e.1.2 _ (h.succ_nat ni)).1
      obtain ⟨V,m,b,f⟩ := trim_open h t u
      obtain ⟨B,p⟩ := h.separation (cell 1 2 0) (push G fun _ => i) D
      have g' (X) : M.mem X B ↔ M.mem X D ∧ M.atPair G i X := by
        rw [p,cell_ok _ h]
        rfl
      have j : M.mem V B := (g' _).mpr ⟨m,(r _ ni _ m).mpr ⟨b,fun x rx v' => f _ (l x rx v')⟩⟩
      obtain ⟨L,c,b'⟩ := w B (fun x z => ((g' x).mp z).1) (h.ne_empty j)
      obtain ⟨m',l'⟩ := (g' L).mp c
      refine ⟨L,m',⟨m',l',fun x v' u' => b' x ((g' _).mpr ⟨v',u'⟩)⟩,?_⟩
      rintro x ⟨v',u',a'⟩
      exact (y _ _ v' m').resolve_right fun z =>
        z.elim (a' _ m' l') (b' _ ((g' _).mpr ⟨v',u'⟩)))
  exact ⟨F,D,m,fun i ni => (r i ni _ (o _ ni).1).mp (o _ ni).2.1⟩
end Brief824.Degree
