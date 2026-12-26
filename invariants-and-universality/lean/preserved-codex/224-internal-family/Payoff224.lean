import Couple224
open IU16410 IU823FO
noncomputable section
namespace IU224
universe u
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
variable {M : Model.{u}}


def Lead (p q : F M) (n : N M) := ∃ i, n < p i ∧ ∀ j, j < i → ¬ n < q j

def ahead (M : Model.{u}) (p q n : M.obj) := ∃ i, M.mem i M.omega ∧
  M.mem n (read M p i) ∧ ∀ j, M.mem j M.omega → M.mem j i → ¬ M.mem n (read M q j)

def race (M : Model.{u}) (T k p q : M.obj) := onSet M T fun t => ahead M p q (read M k t)

variable [Logic M] {Γ : Type u} {A : Ctx M Γ}

theorem graph_read {p : F M} {P : M.obj} (g : Graph p P) (i : N M) :
    read M P i.v = (p i).v := by
  have h (z) (hz : M.atPair P i.v z) : z = (p i).v := by
    obtain ⟨j,e⟩ := (g _).mp hz
    have a : i = j := by cases i; cases j; simp only [N.mk.injEq]; exact (Logic.op e).1
    rw [a]; exact (Logic.op e).2
  exact h _ (unique (P:=M.atPair P i.v) ⟨_,(g _).mpr ⟨i,rfl⟩⟩
    fun x y a b => (h x a).trans (h y b).symm)

theorem race_read (T k : M.obj) {p q : F M} {P Q t : M.obj} (g : Graph p P) (h : Graph q Q)
    (n : N M) (e : read M k t = n.v) :
    M.mem t (race M T k P Q) ↔ M.mem t T ∧ Lead p q n := by
  rw [race,on_iff _ (p:=fun t => ahead M P Q (read M k t)) (by unfold ahead; code224),e]
  apply and_congr_right; intro _
  constructor
  · rintro ⟨i,hi,u,v⟩
    let j : N M := ⟨i,hi⟩
    refine ⟨j,?_,fun l r => ?_⟩
    · change M.mem n.v (p j).v; rw [← graph_read g j]; exact u
    · change ¬ M.mem n.v (q l).v; rw [← graph_read h l]; exact v _ l.ok r
  · rintro ⟨i,u,v⟩
    refine ⟨i.v,i.ok,by rw [graph_read g i]; exact u,fun j hj r => ?_⟩
    let l : N M := ⟨j,hj⟩
    change ¬ M.mem n.v (read M Q l.v)
    rw [graph_read h]; exact v l r

theorem graph_maps {p : F M} {P : M.obj} (g : Graph p P) : Maps M M.omega M.omega P := by
  constructor
  · intro i hi
    let j : N M := ⟨i,hi⟩
    change M.mem (read M P j.v) _
    rw [graph_read g]; exact (p j).ok
  intro z; rw [g]
  exact ⟨fun ⟨i,e⟩ => ⟨_,i.ok,by rw [graph_read g]; exact e⟩,
    fun ⟨i,hi,e⟩ => ⟨⟨i,hi⟩,e.trans (congrArg (M.ordered i) (graph_read g ⟨i,hi⟩))⟩⟩

omit [Logic M] in
theorem maps_graph {P : M.obj} (h : Maps M M.omega M.omega P) :
    ∃ p : F M, Graph p P := by
  refine ⟨fun i => ⟨_,h.1 _ i.ok⟩,fun z => (h.2 z).trans ?_⟩
  exact ⟨fun ⟨i,hi,e⟩ => ⟨⟨i,hi⟩,e⟩,fun ⟨i,e⟩ => ⟨_,i.ok,e⟩⟩

theorem game (T U k : M.obj) (ad : AD M) :
    ∃ turn s, Inside (M:=M) s ∧ ∀ p q : F M, ∀ P Q, Graph p P → Graph q Q →
      follows s p q turn → (M.mem (race M T k P Q) U ↔ turn) := by
  let X := space M M.omega M.omega
  let L := fun P Q => M.mem P X ∧ M.mem Q X ∧ M.mem (race M T k P Q) U
  let R := fun z => ∃ P Q, z = M.ordered P Q ∧ L P Q
  have d : D (base M) R := by
    unfold R L; cell224
    all_goals first | place224 | (unfold race; apply setV; unfold ahead; code224)
  let W := onSet M (M.power (M.power X)) R
  have sub (z) (hz : M.mem z W) : ∃ p q, pairPlay (M:=M) p q z := by
    obtain ⟨_,P,Q,e,u,v,_⟩ := (on_iff _ d _).mp hz
    obtain ⟨p,hp⟩ := maps_graph ((maps_iff _ _ _).mp u)
    obtain ⟨q,hq⟩ := maps_graph ((maps_iff _ _ _).mp v)
    exact ⟨p,q,P,Q,hp,hq,e⟩
  have pickWin : ∃ turn, Wins M W turn := by
    rcases ad W sub with h|h
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
  obtain ⟨turn,s,hs,w⟩ := pickWin
  refine ⟨turn,s,hs,fun p q P Q g h a => Iff.trans ?_ (w p q ⟨_,g⟩ ⟨_,h⟩ a)⟩
  constructor
  · intro e
    have u : M.mem P X := (maps_iff _ _ _).mpr (graph_maps g)
    have v : M.mem Q X := (maps_iff _ _ _).mpr (graph_maps h)
    refine ⟨_,⟨P,Q,g,h,rfl⟩,(on_iff _ d _).mpr ⟨(M.power_spec _ _).mpr ?_,P,Q,rfl,u,v,e⟩⟩
    intro y hy
    apply (M.power_spec _ _).mpr
    intro x hx
    rcases (M.pair_spec _ _ _).mp hy with rfl|rfl <;>
      rcases (M.pair_spec _ _ _).mp hx with rfl|rfl <;> assumption
  rintro ⟨z,⟨P',Q',g',h',rfl⟩,hW⟩
  obtain ⟨_,A,B,e,_,_,b⟩ := (on_iff _ d _).mp hW
  have x := M.ext P P' fun z => (g z).trans (g' z).symm
  have y := M.ext Q Q' fun z => (h z).trans (h' z).symm
  rwa [x,y,(Logic.op e).1,(Logic.op e).2]

end IU224
