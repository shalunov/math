import RankedMaximum824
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

open UnionCode
variable {N : Sets.{u}} (j : Inner M N) {r : M.obj}

include h in
theorem forced_side (a : absoluteness M p q) (w : works M W) (t : turns M E)
    (rr : real M r) (v : cone M (fun x => I M q x r))
    (m : strategy M S) {side : Bool} (win : wins M E q r S side) : side = true := by
  obtain ⟨s,u,_,d⟩ := as_real h W side m
  obtain ⟨f,b,y⟩ := constant_coded h u
  obtain ⟨Y,k,l⟩ := recode_play h w t b side
  have g : describes h W (M.app f r) S := by rwa [y _ rr]
  exact (signed_evaluation h a rr (Word.image k.1 rr) v win
    (fun _ rx h' _ => l _ _ rr rx h' _ m g)).1

def difficultRegion (q : M.obj) :=
  ∃ C Q V S W E a b T f, classes M C Q V ∧
    (∀ X, M.sub X Q → ∃ U, familySup M Q X U) ∧
    randomCalculus j.inside Q V S ∧ candidates j Q V S q ∧
    works M W ∧ works N (j.i W) ∧ turns M E ∧ turns N (j.i E) ∧
    (∀ r, real M r → ∃ U s, strategy M U ∧ wins M E q r U true ∧
      real M s ∧ onBit M s (zero j.inside) ∧ describes j.inside W s U ∧
      strategy N (j.i U) ∧ describes j.outside (j.i W) (j.i s) (j.i U) ∧
      wins N (j.i E) (j.i q) (j.i r) (j.i U) true ∧
      ∃ g, real M g ∧ certificate j (wins M E q r U true) g) ∧
    maximalReading j Q V S W E q a b T f ∧ condition M b ∧
    (∀ d, strengthens M d b → ∀ R g, namesReal M Q R g →
      forcedPlay j.inside Q V S W E q d g)

theorem residual (b : probabilityBoard j p q)
    (n : ¬cone M (fun x => I M p x x)) : difficultRegion j q := by
  obtain ⟨_,c,_,_,v,C,Q,V,R,W,E,a,l,T,f,t,s,o,y,w,u,e,d,r,m,k,g⟩ := b
  have h' := m.1.2.2.2.2
  refine ⟨C,Q,V,R,W,E,a,l,T,f,t,s,o,y,w,u,e,d,?_,m,⟨h'.1,fun z => n (k z)⟩,
    fun _ x => g _ x.1 x.2⟩
  intro i ri
  obtain ⟨side,U,A,f',win,j',p',y'⟩ := r _ ri
  obtain ⟨x,rx,b'⟩ := v _ ri
  have z := forced_side j.inside c w e ri ⟨x,rx,fun _ h i => (b' _ h i).1⟩ f' win
  subst side
  exact ⟨_,_,f',win,j',p'.mpr rfl,y'⟩

theorem inner_orders {a : M.obj} (l : ∀ x, inside M a x) (h : ZF M) :
    ∀ D, ∃ R, wellOrder M D R := by
  intro D
  obtain ⟨R,e,_⟩ := Relative.well_order h (A:=D) (fun x _ => l x)
  exact ⟨R,e⟩
end Brief824.Degree
