import IU631Vertical
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

namespace PairTest
open IU622F (Signal DenseAt cantor CantorDomain)



variable {κ : M.obj} {f : Real M → M.obj}

def earliest (M : Model.{u}) (κ a b : M.obj) :=
  select M κ (M.pair (M.ordered M.empty a) (M.ordered M.empty b)) M.empty

theorem earliestV (κ : M.obj) (ha : V A a) (hb : V A b) :
    V A (fun t => earliest M κ (a t) (b t)) := by
  apply V.pick (r:=fun t => Readout M κ
    (M.pair (M.ordered M.empty (a t)) (M.ordered M.empty (b t))) M.empty) (V.const _)
  unfold Readout First Query ix
  fo

theorem symmetric (κ a b : M.obj) : earliest M κ a b = earliest M κ b a := by
  unfold earliest
  have sw (x y) : M.pair x y = M.pair y x :=
    M.ext _ _ (fun t => (M.pair_spec _ _ _).trans (or_comm.trans (M.pair_spec _ _ _).symm))
  rw [sw]

theorem oneOf (l : Linear M κ) {a b : M.obj} (ha : IndexVal M κ a) :
    earliest M κ a b = a ∨ earliest M κ a b = b := by
  let I := M.pair (M.ordered M.empty a) (M.ordered M.empty b)
  rcases (selectSpec l I M.empty) with ⟨e,n⟩|⟨p,x,y,z,r,g⟩
  · rcases ha with h|⟨p,x,y,z,hp,hx,hy,hz,u⟩
    · exact .inl (e.trans h.symm)
    · exact (n ⟨p,x,y,z,hp,hx,hy,hz,(M.pair_spec _ _ _).mpr (.inl (by rw [u]))⟩).elim
  · rcases (M.pair_spec _ _ _).mp r.1.2.2.2.2 with k|k
    · exact .inl (g.trans (op_inj (M:=M) k).2)
    · exact .inr (g.trans (op_inj (M:=M) k).2)

def oneRow (x : Real M) := M.singleton (M.ordered (0 : N M).v (cantor x))

theorem onlyZero {z : M.obj} (h : M.mem z (1 : N M).v) : z = (0 : N M).v :=
  congrArg N.v (beforeOne (i:=⟨z,IU622.nat_sub (IU622F.zf M) _ (1:N M).ok z h⟩) h)

theorem inRow (x : Real M) (z : M.obj) :
    M.mem z (oneRow x) ↔ z = M.ordered (0 : N M).v (cantor x) :=
  (M.pair_spec _ _ _).trans ⟨fun h => h.elim id id,Or.inl⟩

theorem readRowZero (x : Real M) : read M (oneRow x) (0 : N M).v = cantor x :=
  pick_spec (p:=M.atPair (oneRow x) (0 : N M).v) ((inRow _ _).mpr rfl)
    fun _ h => (op_inj (M:=M) ((inRow _ _).mp h)).2

theorem rowMap {C : M.obj} (hc : CantorDomain M C) (x : Real M) :
    (IU622F.native M).Map (oneRow x) (1 : N M).v C := by
  apply (IU622.graph_iff (IU622F.zf M) _ _ _).mp
  refine ⟨fun t h => ⟨_,_,next (0:N M),(inRow x _).mp h⟩,?_⟩
  intro i hi
  rw [onlyZero hi]
  exact ⟨_,(hc _).mpr (IU622F.cantor_ok x),(inRow x _).mpr rfl,
    fun _ h => (op_inj (M:=M) ((inRow x _).mp h)).2⟩

theorem rowInj {x y : Real M} (e : oneRow x = oneRow y) : x = y := by
  have h := (readRowZero x).symm.trans ((congrArg (fun z => read M z (0:N M).v) e).trans
    (readRowZero y))
  rw [← IU622F.real_cantor x,h,IU622F.real_cantor]

theorem cantorV (hx : RV A x) : V A (fun t => cantor (x t)) := hx.bit.graph
theorem oneV (hx : RV A x) : V A (fun t => oneRow (x t)) :=
  ((V.const _).ord (cantorV hx)).pair ((V.const _).ord (cantorV hx))

theorem compareGraph (κ : M.obj) (hf : Field f) :
    ∃ G, ∀ x y, IU622F.fiber M G M.empty (oneRow x) (cantor y) ↔
      earliest M κ (f x) (f y) = f x := by
  let P := fun t => ∃ x y : Real M, t = M.ordered M.empty (M.ordered (oneRow x) (cantor y)) ∧
      earliest M κ (f x) (f y) = f x
  have d : D (base M) P := by
    unfold P
    repeat' first | with_reducible apply earliestV | with_reducible apply oneV
                  | with_reducible apply cantorV | with_reducible apply hf.graph | word1
  let T := M.power (M.power (M.power M.omega))
  let B := M.power (bound M M.omega T)
  obtain ⟨G,e⟩ := sep (bound M (M.singleton M.empty) (bound M B T)) d
  refine ⟨G,fun x y => ?_⟩
  rw [IU622F.fiber,Sets.atPair,e]
  constructor
  · rintro ⟨_,r,s,k,u⟩
    obtain ⟨a,b⟩ := op_inj (M:=M) (op_inj (M:=M) k).2
    have sy : y = s := by rw [← IU622F.real_cantor y,b,IU622F.real_cantor]
    rwa [rowInj a,sy]
  · intro h
    have b : M.mem (oneRow x) B := by
      apply (M.power_spec _ _).mpr
      intro t ht
      rw [(inRow x _).mp ht]
      exact insidePair (0:N M).ok (graph_bound (IU622F.cantor_graph _))
    exact ⟨insidePair ((M.pair_spec _ _ _).mpr (.inl rfl))
      (insidePair b (graph_bound (IU622F.cantor_graph _))),x,y,rfl,h⟩
end PairTest
end IU631FO
