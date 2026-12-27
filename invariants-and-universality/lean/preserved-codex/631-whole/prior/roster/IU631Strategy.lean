import IU631Alternate
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

namespace Alternating
variable {p q r s : Fn M} {u v : Γ → Fn M}


def keyOf (first : Bool) (p q : Fn M) (n : N M) :=
  if first then cp n (history p q n) else cp (cp n (history p q n)) (p n)
def len (first : Bool) (n : N M) := if first then ev n else S (ev n)

theorem keyD (first : Bool) (h : FnV A u) (g : FnV A v) (l : Num A i) :
    Num A (fun t => keyOf first (u t) (v t) (i t)) := by
  have m := l.cp (Num.history h g l)
  cases first
  · exact m.cp (h.call l)
  · exact m

theorem lenD (first : Bool) (h : Num A i) : Num A (fun t => len first (i t)) := by
  cases first
  · exact (h.add h).s
  · exact h.add h

def Act (first : Bool) (S : M.obj) (t k : N M) :=
  ∃ (a b : M.obj) (n : N M) (z : M.obj), t = keyOf first (val M a) (val M b) n ∧
    Header (val M a) (val M b) (len first n) z ∧ M.mem (M.ordered z k.v) S

def strat (first : Bool) (S : M.obj) (t : N M) := pick 0 (Act first S t)

theorem stratIn (first : Bool) (S : M.obj) : Inside (strat (M:=M) first S) := by
  apply graph_exists
  apply Num.pick (r:=fun a => Act first S (asN M a))
  unfold Act
  repeat' first | with_reducible apply keyD | with_reducible apply headerD
                | with_reducible apply lenD | with_reducible apply FnV.rd | word1

theorem evOrder {i n : N M} (h : ev i < ev n) : i < n := by
  rcases split_lt i n with a|a
  · exact a
  · exact (nlt (ll (monoL n a) (monoR i a)) h).elim

theorem headerSame (h : Inside p) (g : Inside q) (u : Inside r) (v : Inside s)
    {first : Bool} {n m : N M} {a b : M.obj}
    (eq : keyOf first p q n = keyOf first r s m)
    (e : Header p q (len first n) a) (f : Header r s (len first m) b) : a = b := by
  have pair : cp n (history p q n) = cp m (history r s m) := by
    cases first
    · exact (cp_inj eq).1
    · exact eq
  obtain ⟨rfl,w⟩ := cp_inj pair
  have d := (history_exact h g u v _).mp w
  have t (j : N M) (l : j < len first n) : moves p q j = moves r s j := by
    obtain ⟨i,rfl|rfl⟩ := parity j
    · rw [atEven,atEven]
      cases first
      · have a : ev i ≤ ev n := ltS.mp l
        rcases a with a|a
        · rw [evInj a]
          exact (cp_inj eq).2
        · exact (d i (evOrder a)).1
      · exact (d i (evOrder l)).1
    · rw [atOdd,atOdd]
      cases first
      · exact (d i (evOrder (ss.mp l))).2
      · exact (d i (evOrder (IU823FO.trans (next _) l))).2
  exact M.ext _ _ (fun z => (e z).trans ((exists_congr fun j =>
    and_congr_right fun l => by rw [t j l]).trans (f z).symm))

theorem actIff (h : Inside p) (g : Inside q)
    {first : Bool} {n : N M} {a : M.obj}
    (e : Header p q (len first n) a) (T : M.obj) (k : N M) :
    Act first T (keyOf first p q n) k ↔ M.mem (M.ordered a k.v) T := by
  constructor
  · rintro ⟨u,v,m,b,eq,f,r⟩
    rwa [headerSame h g (fnVal M u) (fnVal M v) eq e f]
  · exact fun r => ⟨graphOf p,graphOf q,n,a,by rw [h.graph.fun_eq,g.graph.fun_eq],
      by rw [h.graph.fun_eq,g.graph.fun_eq]; exact e,r⟩

end Alternating
end IU631FO
