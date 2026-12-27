import IU13BLAlgebra

/-! Closure under the four operations on internal formulas at a fixed
arity, including the projection clause for witnesses on both sides. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {n W U R S A B D i j p s X N : M.obj}
open IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU13B1.SmallNames Emb.Eval
variable {P : IU11121.Forcing.Order M.toSets} (C : Presentation P)
    {G : Set M.obj} (g : Generic P G)
    {Q : IU11121.Forcing.Order M.toSets} (L : Presentation Q)
    {Z : Set M.obj} (z : Generic Q Z)
    {T Y K F V D' : (extension L z).obj}
    {θ H J r k : M.obj}
variable {F' Y' : (extension L z).obj}

include g in
theorem closed (tx : M.isTrans X) (tn : M.isTrans N) (a : Elementary M X N J)
    (mr : M.mem C.edges X) (fr : M.app J C.edges = C.edges)
    (mn : M.mem n X) (fn' : M.app J n = n) (fi : ∀ i, M.mem i n → M.app J i = i)
    (mw : M.mem W X) (tw : M.isTrans W)
    (mu : M.mem U X) (tu : Tuples M n W U) (ft : FitsTables M C.carrier U X)
    (ms : M.mem S X) (c : CompleteRows C W S)
    (tf : Trace (base L z) G T)
    (w : World (extension L z) T (check L z W) Y)
    (w' : World (extension L z) T (check L z (M.app J W)) Y')
    (v : codes (extension L z) (check L z n) Y F)
    (v' : codes (extension L z) (check L z n) Y' F') :
    ∃ O, Closed (extension L z) (check L z n) Y Y' F F' O ∧
      ∀ K K', (extension L z).atPair O K K' ↔ Models (base L z) G T X J n U F F' K K' := by
  let e := base L z
  let E := extension L z
  have tu' := transfer_tuples a tx tn mn mw mu tu
  rw [fn'] at tu'
  have tw' := a.map_trans tn mw tw
  have c' := a.completeRows tx tn C mr fr mw ms c
  obtain ⟨O,d⟩ := algebra_set tf a.1 tu tu' v v'
  refine ⟨O,⟨?_,?_,?_,?_⟩,d⟩
  · intro p q hp hq D D' r
    obtain ⟨i,hi,rfl⟩ := (e.members _ _).mp hp
    obtain ⟨k,hk,rfl⟩ := (e.members _ _).mp hq
    have main (b : Prop) (h : atom E F D (e.j i) (e.j k) b)
        (h' : atom E F' D' (e.j i) (e.j k) b) : E.atPair O D D' := by
      obtain ⟨A,ma,y⟩ := make_atom C ft tu tw c hi hk b
      have y' := transfer_atom a tx tn mr ms mn mw mu (tx _ mn _ hi) (tx _ mn _ hk)
        ma tu hi hk y
      rw [fr,fi i hi,fi k hk] at y'
      exact (d _ _).mpr ⟨A,ma,atom_meaning C g L z tf tu tw c hi hk y h,
        atom_meaning C g L z tf tu' tw' c' hi hk y' h'⟩
    exact r.elim (fun l => main True l.1 l.2) (fun l => main False l.1 l.2)
  · intro D D' hp B B' b b'
    obtain ⟨A,ma,l,l'⟩ := (d _ _).mp hp
    obtain ⟨R,mr',r⟩ := make_and C ft A A
    obtain ⟨V,mv,t⟩ := make_neg C ft R
    have rr := transfer_and a tx tn mr mu ma ma mr' r
    have tt := transfer_neg a tx tn mr mu mr' mv t
    rw [fr] at rr tt
    exact (d _ _).mpr ⟨V,mv,neg_meaning C g l r t b,neg_meaning C g l' rr tt b'⟩
  · intro D D' B B' hp hq K K' k k'
    obtain ⟨A,ma,l,l'⟩ := (d _ _).mp hp
    obtain ⟨I,mi,t,t'⟩ := (d _ _).mp hq
    obtain ⟨R,m,b⟩ := make_and C ft A I
    have r := transfer_and a tx tn mr mu ma mi m b
    rw [fr] at r
    exact (d _ _).mpr ⟨R,m,and_meaning C g l t b k,and_meaning C g l' t' r k'⟩
  · intro p hp D D' h K K' k k'
    obtain ⟨i,hi,rfl⟩ := (e.members _ _).mp hp
    obtain ⟨A,ma,l,l'⟩ := (d _ _).mp h
    obtain ⟨B,mb,b⟩ := make_ex C ft tu i A
    have r := transfer_ex a tx tn mr mn mw mu (tx _ mn _ hi) ma mb tu b
    rw [fr,fn',fi i hi] at r
    exact (d _ _).mpr ⟨B,mb,ex_meaning C g tu tw w v hi l b k,
      ex_meaning C g tu' tw' w' v' hi l' r k'⟩

end IU13B1.Large.Lift
