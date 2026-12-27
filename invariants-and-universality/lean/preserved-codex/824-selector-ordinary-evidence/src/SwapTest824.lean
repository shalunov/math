import Swap824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
open IU16410
namespace Brief824.Swap
open Indexed UnionCode
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

theorem first (k : O M) : sw h (pair h (zero h) k) = pair h (one h) k := by
  simp only [sw_pair,exchange,ite_true]
theorem second (k : O M) : sw h (pair h (one h) k) = pair h (zero h) k := by
  rw [← first,twice]
theorem fixed (a k : O M) (z : a ≠ zero h) (o : a ≠ one h) :
    sw h (pair h a k) = pair h a k := by
  rw [sw_pair,exchange,ite_eq_right z,ite_eq_right o]

theorem correct {p q x y V U : M.obj} (t : transposed h p q)
    (c : Circuit.correct M p y x V) (s : M.sub U M.omega)
    (v : ∀ i, Holds M U i ↔ Holds M V (sw h i)) : Circuit.correct M q x y U := by
  refine ⟨s,?_⟩
  intro a k i r
  let l : O M := ⟨k,r.2.1⟩
  have oz : M.mem M.empty M.two := h.zero_le (h.succ_nat h.zero_nat)
  have oo : M.mem M.one M.two := (h.succ_iff ..).mpr (.inl rfl)
  have ne := h.zero_ne_one
  by_cases z : a = M.empty
  · subst a
    rw [Address.index_unique h r (Indexed.index h (zero h) l)]
    have e := v (pair h (zero h) l)
    rw [first,(leaves h c l).2] at e
    change M.mem _ U ↔ M.app x k = M.one at e
    grind
  by_cases o : a = M.one
  · subst a
    rw [Address.index_unique h r (Indexed.index h (one h) l)]
    have e := v (pair h (one h) l)
    rw [second,(leaves h c l).1] at e
    change M.mem _ U ↔ M.app y k = M.one at e
    grind
  let m : O M := ⟨a,r.1⟩
  let w : O M := ⟨i,r.2.2.1⟩
  have fix : sw h w = w := by
    have e : w = pair h m l := Subtype.ext (Address.index_unique h r (Indexed.index h m l))
    rw [e]
    exact fixed h m l (fun u => z (congrArg Subtype.val u)) (fun u => o (congrArg Subtype.val u))
  have g : ¬ M.mem a M.two := fun u => (h.bool_choice u).elim z o
  have orig := c.2 a k i r
  have u := v w
  rw [fix] at u
  simp only [z,o,g,false_and,false_or,not_false_eq_true,true_and] at orig ⊢
  refine u.trans (orig.trans ?_)
  constructor
  · intro a' j ij uj
    let b : O M := ⟨j,s j uj⟩
    have e := (t w b).mp ij
    rw [fix] at e
    exact a' _ e ((v b).mp uj)
  · intro a' j ij vj
    let b : O M := ⟨j,c.1 _ vj⟩
    have e := t w (sw h b)
    have f := v (sw h b)
    rw [twice,fix] at e
    rw [twice] at f
    exact a' _ (e.mpr ij) (f.mpr vj)

theorem test {p q : M.obj} (cp : code M p) (cq : code M q) (t : transposed h p q)
    {x y : M.obj} (rx : real M x) (ry : real M y) :
    I M q x y ↔ I M p y x := by
  obtain ⟨V,c,_⟩ := Circuit.semantics h cp ry rx
  obtain ⟨U,s,v⟩ := pull h V
  have r := correct h t c s v
  have z := numbers h
  have f : sw h (pair h (two h) (zero h)) = pair h (two h) (zero h) := by
    apply fixed <;> grind
  exact (emitted h cq rx ry r (zero h)).trans ((v _).trans
    (by simp only [f];exact (emitted h cp ry rx c (zero h)).symm))

variable (j : Inner N M)
theorem commutes (i : O N) : sw j.outside (Bad.up j i) = Bad.up j (sw j.inside i) := by
  obtain ⟨a,k,rfl⟩ := decompose j.inside i
  rw [← Bad.address,sw_pair,sw_pair]
  have e : exchange j.outside (Bad.up j a) = Bad.up j (exchange j.inside a) := by
    unfold exchange
    rw [(Bad.starts j).1,(Bad.starts j).2.1]
    have x := Bad.same_number j a (zero j.inside)
    have y := Bad.same_number j a (one j.inside)
    grind
  rw [e,Bad.address]

theorem lift {p q : N.obj} (cp : code N p) (cq : code N q) (t : transposed j.inside p q) :
    transposed j.outside (j.i p) (j.i q) := by
  intro x y
  obtain ⟨a,rfl⟩ := Bad.onto j x
  obtain ⟨b,rfl⟩ := Bad.onto j y
  rw [commutes,commutes]
  exact (j.edge_iff cq.1 a.val b.val).trans
    ((t a b).trans (j.edge_iff cp.1 (sw j.inside a).val (sw j.inside b).val).symm)
end Brief824.Swap
