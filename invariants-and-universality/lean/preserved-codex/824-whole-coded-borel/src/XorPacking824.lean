import XorWords824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {z x y s t u n l k U V A D f J : M.obj}
include h

theorem xor_open (f' : xorFamily M z U V) (rx : real M x)
    (e : xorAt M z M.omega x y) (o : openCover M U y) : openCover M V x := by
  obtain ⟨t,l,j,nl,m,q⟩ := o
  obtain ⟨s,w,p⟩ := Game.initial h rx ⟨l,nl⟩
  exact ⟨s,l,(f' s l nl w).mpr ⟨t,j,m,xor_prefix (fun _ b => h.lt_nat nl b) e p q⟩,nl,w,p⟩

theorem xor_covered (f' : xorFamily M z U V) (nn : nat M n) (e : xorAt M z n x y)
    (my : M.Map y n M.two) (b : covered M V n x) : covered M U n y := by
  obtain ⟨_,s,l,g,d,nl,w,p⟩ := b
  obtain ⟨t,j,m,c⟩ := (f' s l nl w).mp g
  have sub : M.sub l n := by
    rcases (h.succ_iff ..).mp d with rfl|a
    · exact fun _ => id
    · exact (ZF.downward h.omega_ord nn).1 l a
  refine ⟨my,t,l,j,d,nl,m,?_⟩
  intro i a
  refine h.bit_present (my.2 _ (sub i a)).1 (m.2 _ a).1 ?_
  rw [e _ (sub i a),c _ a,p _ a]

/-- Precompose a packing by any internal injection on its first coordinate. -/
theorem pull_packing (nk : nat M k) (nn : nat M n)
    (m : M.Map f A D) (i : M.InjOn f A) (p : packs M k n D J) :
    ∃ K, packs M k n A K := by
  obtain ⟨R,a⟩ := level_exists h nk
  obtain ⟨S,b⟩ := level_exists h nn
  let q := someQ (someQ (someQ (someQ (both (ord 4 0 1) (both (ord 0 3 2)
    (someQ (both (cell 6 4 0) (jobF 7 0 3 2))))))))
  obtain ⟨K,d⟩ := h.separation q (push f fun _ => J) (prodBound M (prodBound M A R) S)
  have r (s u v) (t : M.mem s A) (u' : M.Map u k M.two) (v' : M.Map v n M.two) :
      job M K s u v ↔ job M J (M.app f s) u v := by
    have g := bounded_pair h (bounded_pair h t ((a u).mpr u')) ((b v).mpr v')
    rw [job,Sets.atPair,d,and_iff_right g]
    simp only [q,some_ok,both_ok,ord_ok _ h,cell_ok _ h,job_ok h,push]
    constructor
    · rintro ⟨x,y,w,_,e,rfl,_,j,z'⟩
      obtain ⟨e',rfl⟩ := h.ordered_inj e
      obtain ⟨rfl,rfl⟩ := h.ordered_inj e'
      rw [(h.fmap m j).2]
      exact z'
    · exact fun c => ⟨s,u,v,_,rfl,rfl,_,(m.2 _ t).2,c⟩
  refine ⟨K,?_,?_⟩
  · intro s t u u'
    obtain ⟨v,v',e⟩ := p.1 _ (m.2 _ t).1 u u'
    exact ⟨v,v',(r _ _ _ t u' v').mpr e⟩
  · intro x y u w v x' y' u' w' v' l j
    obtain ⟨e,g⟩ := p.2 _ _ _ _ _ (m.2 _ x').1 (m.2 _ y').1 u' w' v'
      ((r _ _ _ x' u' v').mp l) ((r _ _ _ y' w' v').mp j)
    exact ⟨i _ _ x' y' e,g⟩

theorem xor_embedding (rz : real M z) (nn : nat M n) (f' : xorFamily M z U V)
    (d : ∀ t, covered M U n t → M.mem t D) :
    ∃ A, (∀ s, covered M V n s → M.mem s A) ∧ embeds M A D := by
  obtain ⟨R,w⟩ := level_exists h nn
  obtain ⟨A,a⟩ := h.separation (atLevelF 1 2 3 4 0)
    (push M.omega (push M.two (push V fun _ => n))) R
  have u (s) : M.mem s A ↔ covered M V n s := by
    rw [a,level_ok h _ _ _ _ _ _ rfl rfl nn,w]
    exact ⟨And.right,fun e => ⟨e.1,e⟩⟩
  let P := fun s t => M.Map t n M.two ∧ xorAt M z n s t
  let v := push n (push M.two (push z fun _ => M.one))
  obtain ⟨g,m,j⟩ := h.tabulate (D := A) (Y := D) P (both (mapGraph 0 3 4) (xorF 5 3 2 0 6)) v
    (by
      intro s b t l
      rw [both_ok,mapGraph_ok h]
      exact and_congr_right (fun y => xor_ok h _ _ _ _ _ _ rfl rz nn ((u s).mp b).1 y))
    (by
      intro s b
      obtain ⟨t,r,e⟩ := xor_word h rz nn ((u s).mp b).1
      exact ⟨t,d _ (xor_covered h f' nn e r ((u s).mp b)),⟨r,e⟩,
        fun _ k => xor_single h k.1 r k.2 e⟩)
  refine ⟨A,fun s => (u s).mpr,g,m,?_⟩
  intro x y a' b' l
  have z' := (j x a').2
  rw [l] at z'
  exact xor_single h ((u x).mp a').1 ((u y).mp b').1 (xor_symm z') (xor_symm (j y b').2)

theorem xor_small (rz : real M z) (nk : nat M k) (f' : xorFamily M z U V)
    (u' : smallOpen M U k) : smallOpen M V k := by
  intro n nn
  obtain ⟨D,d,J,p⟩ := u' n nn
  obtain ⟨A,a,f,m,i⟩ := xor_embedding h rz nn f' d
  exact ⟨A,a,pull_packing h nk nn m i p⟩
end Brief824.Degree
