import IU881Limit
/-! Total relative computations returning zero for unknown and
successor for a certified value from the inspected prefix. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

open IU821FO Computes
variable {p c y : Real M} {o G L B F' f' g' h' : Fn M}


def sample (G : Fn M) (y : Real M) (i n : N M) := G (cp i (Cyl y n))
def tracks (y : Real M) (G f : Fn M) :=
  ∀ i, (∀ n, sample G y i n = 0 ∨ sample G y i n = S (f i)) ∧
  ∃ m, ∀ n, m ≤ n → sample G y i n = S (f i)

theorem sampleN (u : Inside G) (y : Real M) (a : Num A i) (b : Num A j) :
    Num A (fun t => sample G y (i t) (j t)) :=
  (FnV.fixed u).call (a.cp (cylD (RV.const _) b))

def oracleTest (p : Real M) (t : N M) :=
  let j := div2 (lo t)
  if hi j = 0 then S (bit p (lo j))
  else if lo j < lo (hi t) then S (look (hi t) (lo j)) else 0

theorem oracle_comp (p : Real M) : Computes (bit p) (oracleTest p) := by
  have i := ident (o:=bit p)
  have u := (compDiv (bit p)).ap i.left
  exact u.right.ifz (((Computes.self (bitIn _)).ap u.left).succ)
    (u.left.iflt i.right.left (i.right.look u.left).succ (kon _))

theorem oracle_tracks (p y : Real M) : tracks y (oracleTest p) (bit (join p y)) := by
  intro i
  rcases parity i with ⟨j,rfl|rfl⟩
  · have e (n) : sample (oracleTest p) y (ev j) n = S (bit (join p y) (ev j)) := by
      simp only [sample,oracleTest,lo_cp,hi_cp,div_even,ite_true]
      exact congrArg S (join_spec p y j).1.symm
    exact ⟨fun n => .inr (e n),0,fun n _ => e n⟩
  have e (n) : sample (oracleTest p) y (S (ev j)) n =
      if j < n then S (bit (join p y) (S (ev j))) else 0 := by
    simp only [sample,oracleTest,lo_cp,hi_cp,div_odd,ite_eq_right nz,Cyl,lo_tab]
    split
    next h => rw [look_tab (bitIn _) h]; exact congrArg S (join_spec p y j).2.symm
    rfl
  refine ⟨fun n => ?_,S j,fun n h => (e n).trans (ite_eq_left (Sle.mp h))⟩
  rw [e]; split
  · exact .inr rfl
  · exact .inl rfl

def unary (G op : Fn M) (t : N M) := if G t = 0 then 0 else S (op (pred (G t)))

theorem unary_comp {op : Fn M} (a : Computes o G) (b : Computes o op) :
    Computes o (unary G op) :=
  a.ifz (kon _) (b.ap a.prev).succ

theorem unary_tracks (a : tracks y G f') (op : Fn M) :
    tracks y (unary G op) (fun i => op (f' i)) := by
  intro i; obtain ⟨d,m,e⟩ := a i
  have u (n) : sample (unary G op) y i n =
      if sample G y i n = 0 then 0 else S (op (pred (sample G y i n))) := rfl
  have t (n) (v : sample G y i n = S (f' i)) :
      sample (unary G op) y i n = S (op (f' i)) := by
    rw [u,v,ite_eq_right (sn _),pred_s]
  refine ⟨fun n => ?_,m,fun n h => t n (e n h)⟩
  exact (d n).imp (fun v => (u n).trans (ite_eq_left v)) (t n)

def applyTest (G L : Fn M) (t : N M) :=
  if L t = 0 then 0 else G (cp (pred (L t)) (hi t))

theorem apply_comp (a : Computes o G) (b : Computes o L) :
    Computes o (applyTest G L) :=
  b.ifz (kon _) (a.ap (b.prev.pair ident.right))

theorem apply_tracks (a : tracks y G f') (b : tracks y L g') :
    tracks y (applyTest G L) (fun i => f' (g' i)) := by
  intro i; obtain ⟨d,m,e⟩ := b i; obtain ⟨u,l,t⟩ := a (g' i)
  have r (n) (v : sample L y i n = S (g' i)) :
      sample (applyTest G L) y i n = sample G y (g' i) n := by
    unfold sample at *
    rw [applyTest,v,ite_eq_right (sn _),pred_s,hi_cp]
  refine ⟨fun n => ?_,plus m l,fun n h => (r n (e n (ll (leP _ _) h))).trans
    (t n (ll (leQ _ _) h))⟩
  rcases d n with z|z
  · exact .inl (ite_eq_left z)
  rw [r _ z]; exact u n

end IU881.Freeze
