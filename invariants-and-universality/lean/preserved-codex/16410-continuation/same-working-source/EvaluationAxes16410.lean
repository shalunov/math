import GeneratedSpan16410
/-! Instead of evaluating a sum over external supports, use row vectors
and internally coded evaluation functionals on their full ambient space.
Take the small generated spans in each axis. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410.Vec
open ZFCModel Modulus
universe u
variable {M : ZFCModel.{u}} {P : Modulus M} {θ : M.obj}

abbrev Dual (P : Modulus M) (θ : M.obj) := Vec P (space P θ)
def evalCol (P : Modulus M) (θ i : M.obj) : Dual P θ :=
  ofFn _ (fun z => P.read (M.ev z i)) (by res16410)
theorem evalCol_def (P : Modulus M) (θ : M.obj) : DV (singleC M) (evalCol P θ) :=
  DV.fn (F := fun i z => P.read (M.ev z i)) (by vec16410) (fun _ _ h => ofFn_at _ _ h)
theorem col_at (i : M.obj) (x : Vec P θ) :
    (evalCol P θ i).atI x.code=x.atI i := ofFn_at _ _ x.valid

def bit (P : Modulus M) (p : Prop) : P.R := by classical exact if p then 1 else 0
theorem bit_pos (P : Modulus M) {p : Prop} (h : p) : bit P p=1 := by
  unfold bit; split; rfl; contradiction
theorem bit_neg (P : Modulus M) {p : Prop} (h : ¬p) : bit P p=0 := by
  unfold bit; split; contradiction; rfl

theorem defBit {X : Type u} {C : M.Ctx X} {F : X → Prop} (a : DP C F) :
    DR C (fun x => bit P (F x)) := by
  apply DF.graph
  have u : DP (bindC C) (fun x => F x.1) := by
    obtain ⟨l,r⟩ := a
    refine ⟨l,fun k j => ?_⟩
    obtain ⟨p,t⟩ := r k (fun i => j (i+1))
    exact ⟨p,fun x v e => t x.1 v ⟨e.1,fun i => e.2 (i+1)⟩⟩
  apply ((u.both (DP.eq (DF.here _) (DF.const _ M.one))).either
    (u.neg.both (DP.eq (DF.here _) (DF.const _ M.empty)))).congr
  intro x
  dsimp only
  by_cases h : F x.1
  · rw [bit_pos _ h]; simp only [h,true_and,not_true_eq_false,false_and,or_false]; rfl
  · rw [bit_neg _ h]; simp only [h,false_and,not_false_eq_true,true_and,false_or]; rfl

def row (P : Modulus M) (θ R i : M.obj) : Vec P θ :=
  ofFn _ (fun z => bit P (M.atPair R i z)) (by apply defBit; vec16410)

theorem row_def (P : Modulus M) (θ R : M.obj) : DV (singleC M) (row P θ R) :=
  DV.fn (F := fun i z => bit P (M.atPair R i z))
    (by apply defBit; vec16410) (fun _ _ h => ofFn_at _ _ h)
theorem row_at (P : Modulus M) (R i : M.obj) {j} (u : M.mem j θ) :
    (row P θ R i).atI j=bit P (M.atPair R i j) := ofFn_at _ _ u

theorem col_inj (P : Modulus M) {i j} (m : M.mem i θ) (n : M.mem j θ)
    (e : evalCol P θ i=evalCol P θ j) : i=j := by
  apply Classical.byContradiction
  intro no
  obtain ⟨v,h⟩ := represent θ (fun x => bit P (i=x)) (by apply defBit; vec16410)
  have t := col_at i v
  rw [e,col_at,h _ m,h _ n,bit_pos _ rfl,bit_neg _ no] at t
  exact P.distinct t.symm

def linear (y : Dual P θ) := ∀ x x' : Vec P θ,
  y.atI (x+x').code=y.atI x.code+y.atI x'.code

theorem linear_set (P : Modulus M) (θ : M.obj) :
    ∃ S, Closed P (space P θ) S ∧ ∀ y : Dual P θ, M.mem y.code S ↔ linear y := by
  obtain ⟨S,_,e⟩ := set_vec P (space P θ) linear (by unfold linear; vec16410)
  refine ⟨S,⟨(e _).mpr ?_,?_,?_⟩,e⟩
  · intro a b; rw [zero_at (a+b).valid,zero_at a.valid,zero_at b.valid,add_zero]
  · intro y z u v
    apply (e _).mpr
    intro a b
    rw [add_at _ _ (a+b).valid,add_at _ _ a.valid,add_at _ _ b.valid,
      (e _).mp u a b,(e _).mp v a b,add_add_add_comm]
  · intro y u
    apply (e _).mpr
    intro a b
    rw [neg_at _ (a+b).valid,neg_at _ a.valid,neg_at _ b.valid,(e _).mp u a b,neg_add]

structure Axes (P : Modulus M) (θ : M.obj) where
  L : Span P θ θ
  R : Span P (space P θ) θ
  lin : ∀ y, R.has y → linear y
  col : ∀ j, M.mem j θ → R.has (evalCol P θ j)

theorem axes (P : Modulus M) {D} (h : M.InfiniteCard θ) (m : M.AtMost D θ) (A : M.obj) :
    ∃ E : Axes P θ, ∀ i, M.mem i D → E.L.has (row P θ A i) := by
  obtain ⟨L,l,_⟩ := generate h m _ (row_def P θ A)
  obtain ⟨R,r,b⟩ := generate h (M.refl_bound θ) _ (evalCol_def P θ)
  obtain ⟨S,s,t⟩ := linear_set P θ
  refine ⟨⟨L,R,fun _ u => (t _).mp (b S s ?_ _ u),r⟩,l⟩
  intro i m
  apply (t _).mpr
  intro x y
  rw [col_at,col_at,col_at,add_at _ _ m]

end IU16410.Vec
