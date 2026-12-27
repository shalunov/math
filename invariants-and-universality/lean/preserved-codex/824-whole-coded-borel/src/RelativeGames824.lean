import InnerGames824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410
namespace Brief824.Degree
open Relative Game Indexed Approx
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {C Q V S T p f W E d q : M.obj}

def relativeGames (M : Sets.{u}) (p : M.obj) :=
  ∃ (D : Sets.{u}) (e : Inner D M) (a q : D.obj),
    pureZFC D ∧ code D a ∧ e.i a = p ∧
    (∀ x, (∃ y, e.i y = x) ↔ inside M p x) ∧ (∀ y, inside D a y) ∧
    sharesOrdinals e ∧ e.i D.omega = M.omega ∧
    probabilityBoard e a q ∧
    (cone D (fun x => I D a x x) → cone M (fun x => I M p x x)) ∧
    (cone M (fun x => I M p x x) ∨ difficultRegion e q)

def functionGames (M : Sets.{u}) (p f : M.obj) :=
  ∃ (D : Sets.{u}) (j : Inner D M) (a g q t : D.obj),
    pureZFC D ∧ code D a ∧ j.i a = p ∧
    (∀ x, (∃ y, j.i y = x) ↔ inside M p x) ∧ (∀ y, inside D a y) ∧
    sharesOrdinals j ∧ j.i D.omega = M.omega ∧
    represented D a g ∧ Word.allBasic j.inside g ∧
    (∀ x, real D x → M.app f (j.i x) = j.i (D.app g x)) ∧
    code D q ∧ principal D a q ∧ probabilityBoard j q t ∧
    (∀ x r, real M x → real M r → (I M (j.i q) x r ↔ tle M r (M.app f x))) ∧
    (∀ x r, real D x → real D r → (I D q x r ↔ tle D r (D.app g x))) ∧
    (cone D (fun x => I D q x x) → cone M (fun x => tle M x (M.app f x))) ∧
    (cone M (fun x => tle M x (M.app f x)) ∨ difficultRegion j t)

include h
theorem relative_games (c : code M p)
    (g : ∀ x, real M x → ideal M p x)
    (v : ∀ r, real M r → cone M (fun x => I M p x r)) : relativeGames M p := by
  obtain ⟨D,j,a,q,z,ca,u,b,l,o,w,s,d,t⟩ := (degree_random_transfer M h).1 p c
  have vv : ∀ r, real M r → cone M (fun x => I M (j.i a) x r) := u.symm ▸ v
  have m := probability_board j z.2 (inner_orders l j.inside) s.1 s.2.1 (d g).1 vv
  exact ⟨D,j,a,q,z,ca,u,b,l,o,w,m,t,
    Classical.or_iff_not_imp_left.mpr fun n => residual j m fun e => n (t e)⟩

theorem function_games (m : represented M p f)
    (v : ∀ r, real M r → cone M (fun x => tle M r (M.app f x))) : functionGames M p f := by
  obtain ⟨D,j,a,g,q,t,z,ca,u,b,l,o,w,r,m',e,cq,k,s,H,K,_,_,y⟩ :=
    (degree_random_transfer M h).2.2.1 p f m
  have vv : ∀ r, real M r → cone M (fun x => I M (j.i q) x r) := by
    intro i ri
    obtain ⟨x,rx,p'⟩ := v _ ri
    exact ⟨_,rx,fun _ r' d => (H _ _ r' ri).mpr (p' _ r' d)⟩
  have a' := probability_board j z.2 (inner_orders l j.inside) s.1 s.2.1
    (principal_ideal j.inside r k) vv
  have out : cone D (fun x => I D q x x) → cone M (fun x => tle M x (M.app f x)) := by
    rintro ⟨i,ri,l'⟩
    exact y ⟨i,ri,fun _ rx d => (K _ _ rx rx).mp (l' _ rx d)⟩
  exact ⟨D,j,a,g,q,t,z,ca,u,b,l,o,w,r,m',e,cq,k,a',H,K,out,
    Classical.or_iff_not_imp_left.mpr fun n => residual j a' fun z' => n (out z')⟩
end Brief824.Degree
