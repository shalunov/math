import RR.ModelCubeCluster
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Lottery

def readTag (r : Real M) (i : N M) := minim (fun y => bit r (cp i y) = 1)

theorem read_inside (r : Real M) : Inside (readTag r) :=
  graph_exists (minD (P:=fun z y => bit r (cp (asN M z) y) = 1)
    ((bitD (RV.const _) ((Num.norm (V.root _)).up.cp (Num.norm (V.last _)))).eq (Num.const _)))

theorem graph_spec (h : Inside f) (a b : N M) :
    bit (IU823FO.code f) (cp a b) = 1 ↔ f a = b := by
  have t := Num.norm (V.root M)
  have u : Inside (codeFn f) :=
    graph_exists (Num.cond (((FnV.fixed h).call t.lo).eq t.hi) (Num.const _) (Num.const _))
  by_cases e : f a = b <;>
    simp [IU823FO.code,u.bit_tape,codeFn,e,Ne.symm nz]

theorem read_agree {r : Real M} (h : Inside f) (u : Agree r (IU823FO.code f) l)
    (v : cp a (f a) < l) : readTag r a = f a := by
  have p : LocalPred M (fun y => bit r (cp a y) = 1) :=
    fun t => (bitD (RV.const _) ((Num.const _).cp t)).eq (Num.const _)
  have e : bit r (cp a (f a)) = 1 := (u _ v).trans ((graph_spec h _ _).mpr rfl)
  refine Machine.Smallest.eq (min_spec p ⟨_,e⟩) ⟨e,fun i w t => ?_⟩
  have b := u _ (llt (cpMono (refl _) (.inr w)) v)
  exact nlt (.inl ((graph_spec h _ _).mp (b.symm.trans t))) w

def GridFamily (Y : N M → Fn M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M}, Num A i → FnV A (fun z => Y (i z))

theorem GridFamily.row {Y : N M → Fn M} (v : GridFamily Y) (n : N M) : Inside (Y n) :=
  (v (Num.const (A:=base M) n)).internal M.empty

theorem codesD {Y : N M → Fn M} (v : GridFamily Y) :
    RowsD (fun n => IU823FO.code (Y n)) := by
  intro Γ A i a
  have t := Num.norm (V.last A)
  exact FnV.tape (Num.cond (((v a).up.call t.lo).eq t.hi) (Num.const _) (Num.const _))

/-- Every model-definable sequence of dyadic bracket tables with eventually
bounded entries has a single internal simultaneous cluster table. -/
theorem compact_digits {Y : N M → Fn M} (v : GridFamily Y)
    (h : ∀ k i p, i < k → Y k (cp i p) ≤ pow p) :
    ∃ f : Fn M, Inside f ∧ ∀ l b, ∃ k, b ≤ k ∧ l ≤ k ∧
      ∀ i p, i < l → p < l → f (cp i p) = Y k (cp i p) := by
  obtain ⟨r,t⟩ := cluster (Y:=fun n => IU823FO.code (Y n)) (codesD v)
  refine ⟨readTag r,read_inside r,fun l b => ?_⟩
  obtain ⟨k,s,z⟩ := t (S (cp (cp l l) (pow l))) (plus l b)
  have a := ll (leP _ _) s
  refine ⟨k,ll (leQ _ _) s,a,fun i p j u => read_agree (v.row _) z (ltS.mpr ?_)⟩
  exact cpMono (cpMono (.inr j) (.inr u)) (ll (h _ _ _ (tll j a)) (Radius.pow_mono (.inr u)))

theorem depth_large (n : N M) : n < pow n := by
  apply D.ind (r:=fun t => t < pow t) _ _ _ n
  · have t := Num.norm (V.root M)
    exact t.lt (stretchD (Num.const _) t)
  · exact pow_pos _
  intro i h
  have e := strictR (pow i) (pow_pos i)
  rw [p0] at e
  rw [pow,stretch_s]
  exact llt (Sle.mpr h) e

end RR.Internal.Cubical
