import IU823Functions
namespace IU872.ZF.To823
open IU823FO
noncomputable section
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
def past (p q : M.obj) (n : N M) := history (val M p) (val M q) n

theorem pastNum {Γ : Type u} {A : Ctx M Γ} {p q : Γ → M.obj} {n : Γ → N M}
    (hp : V A p) (hq : V A q) (hn : IU823FO.Num A n) :
    IU823FO.Num A (fun a => past (p a) (q a) (n a)) := by
  unfold past history
  apply IU823FO.Num.iter (IU823FO.Num.const _) hn
  apply IU823FO.Num.cp
  · fo
  · apply IU823FO.Num.cp <;> fo

macro "key_form" : tactic => `(tactic| repeat' first
  | fo1
  | with_reducible apply IU872.ZF.To823.pastNum
  | with_reducible apply IU823FO.Num.cp)

theorem past_step (p q : M.obj) (n : N M) :
    past p q (S n) = cp (past p q n) (cp (val M p n) (val M q n)) := by
  apply iter_succ
  intro Γ A i j hi hj
  exact hj.cp (((IU823FO.Num.val (.const p) hi).cp (IU823FO.Num.val (.const q) hi)))

theorem past_eq (p q a b : M.obj) (n : N M) :
    past p q n = past a b n ↔
    ∀ i, i < n → val M p i = val M a i ∧ val M q i = val M b i := by
  have step (x y : M.obj) :
      Step (M:=M) (fun i j => cp j (cp (val M x i) (val M y i))) :=
    fun hi hj => hj.cp ((IU823FO.Num.val (.const x) hi).cp (IU823FO.Num.val (.const y) hi))
  apply D.ind (r:=fun n => past p q n = past a b n ↔
    ∀ i, i < n → val M p i = val M a i ∧ val M q i = val M b i) _ _ _ n
  · key_form
  · unfold past history
    rw [iter_zero _ (step p q),iter_zero _ (step a b)]
    exact ⟨fun _ i e => (lt0 i e).elim,fun _ => rfl⟩
  · intro k ih
    rw [past_step,past_step]
    constructor
    · intro h i e
      obtain ⟨u,v⟩ := cp_inj h
      rcases ltS.mp e with rfl|e
      · exact cp_inj v
      · exact ih.mp u i e
    · intro h
      obtain ⟨s,t⟩ := h k (next _)
      rw [ih.mpr (fun i e => h i (ltS.mpr (.inr e))),s,t]

def Cut (n : N M) (p : M.obj) :=
  ∀ t, M.mem t p ↔ ∃ i : N M, i < n ∧ t = M.ordered i.v (val M p i).v

theorem cut_eq {p a : M.obj} {n : N M} (hp : Cut n p) (ha : Cut n a)
    (e : ∀ i, i < n → val M p i = val M a i) : p = a := by
  apply M.ext
  intro t
  rw [hp,ha]
  exact exists_congr fun i => and_congr_right fun hi => by rw [e i hi]

def key (second : Bool) (n : N M) (p q : M.obj) (w : N M) :=
  let k := cp n (past p q n)
  if second then cp k w else k

def pos (second : Bool) (p q : M.obj) (w : N M) :=
  if second then M.ordered (M.ordered p q) w.v else M.ordered p q

theorem pos_eq {second : Bool} {p q a b : M.obj} {n m w t : N M}
    (hp : Cut n p) (hq : Cut n q) (ha : Cut m a) (hb : Cut m b)
    (e : key second n p q w = key second m a b t) :
    pos second p q w = pos second a b t := by
  have eq : cp n (past p q n) = cp m (past a b m) := by
    cases second
    · exact e
    · exact (cp_inj (show cp (cp n (past p q n)) w = cp (cp m (past a b m)) t from e)).1
  obtain ⟨rfl,r⟩ := cp_inj eq
  have u := (past_eq _ _ _ _ _).mp r
  obtain rfl := cut_eq hp ha (fun i h => (u i h).1)
  obtain rfl := cut_eq hq hb (fun i h => (u i h).2)
  cases second
  · rfl
  · obtain rfl := (cp_inj (show cp (cp n (past p q n)) w = cp (cp n (past p q n)) t from e)).2
    rfl

def assigns (second : Bool) (s : M.obj) (k v : N M) :=
  ∃ (n : N M) (p q : M.obj) (w : N M), Cut n p ∧ Cut n q ∧
    k = key second n p q w ∧ M.mem (M.ordered (pos second p q w) v.v) s

def policy (second : Bool) (s : M.obj) (k : N M) :=
  pick 0 (assigns second s k)

theorem policy_inside (second : Bool) (s : M.obj) : Inside (M:=M) (policy second s) := by
  apply graph_exists
  unfold policy
  apply IU823FO.Num.pick (r:=fun x => assigns second s (asN M x))
  cases second <;> simp only [assigns,Cut,key,pos,Bool.false_eq_true,↓reduceIte] <;> key_form

end
end IU872.ZF.To823
