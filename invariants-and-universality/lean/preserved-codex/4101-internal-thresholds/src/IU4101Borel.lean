import IU4101Tower
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

/- A countable circuit for all basic inverse images at once.
   Inputs are positive basis tests. Each node negates the union of
   its immediate tests and its children. Outputs are unions of nodes.
   All relations of the circuit are sets of ordered pairs of model naturals.
   Well-foundedness tests only subsets that belong to the model. -/

def Matrix (w M : V) := ∀ p, p ∈ M → ∃ i j, i ∈ w ∧ j ∈ w ∧ pair p i j

def Founded (w E : V) := ∀ U, sub U w → ¬ void U →
  ∃ i, i ∈ U ∧ ∀ j, val E i j → j ∉ U

def Eval (w B E L x t : V) := sub t w ∧ ∀ n, n ∈ w →
  (n ∈ t ↔ (¬ ∃ j, val L n j ∧ row B j x) ∧ (¬ ∃ j, val E n j ∧ j ∈ t))

def Reads (w M t k : V) := ∃ n, n ∈ w ∧ val M k n ∧ n ∈ t

def Basic (w X B : V) := graph B (el w) (fun U => sub U X) ∧
  (∀ x, x ∈ X → ∃ i, i ∈ w ∧ row B i x) ∧
  (∀ x y, x ∈ X → y ∈ X → (∀ i, i ∈ w → (row B i x ↔ row B i y)) → x = y)

def Borel (w B B' f : V) :=
  ∃ E L M, Matrix w E ∧ Matrix w L ∧ Matrix w M ∧ Founded w E ∧
  ∀ x y, val f x y → ∃ t, Eval w B E L x t ∧
    ∀ k, k ∈ w → (row B' k y ↔ Reads w M t k)

theorem matrixType {w M i j : V} (h : Matrix w M) (v : val M i j) : i ∈ w ∧ j ∈ w := by
  obtain ⟨p,hp,a⟩ := v
  obtain ⟨k,l,u,b,d⟩ := h p hp
  obtain ⟨rfl,rfl⟩ := pairInj a d
  exact ⟨u,b⟩

theorem matrixSet (H : ZF V) (w : V) (D : V → V → Prop) (p : F) (s : Nat → V)
    (eqn : ∀ z, sat p (push z s) ↔
      ∃ i j, i ∈ w ∧ j ∈ w ∧ pair z i j ∧ D i j) :
    ∃ M, Matrix w M ∧ ∀ i j, val M i j ↔ i ∈ w ∧ j ∈ w ∧ D i j := by
  obtain ⟨a,ha⟩ := H.2.2.2.2.2.1 w
  obtain ⟨b,hb⟩ := H.2.2.2.2.2.1 a
  obtain ⟨M,k⟩ := sep H b (fun z => ∃ i j, i ∈ w ∧ j ∈ w ∧ pair z i j ∧ D i j) p s eqn
  refine ⟨M,?_,?_⟩
  · intro z hz
    obtain ⟨_,i,j,hi,hj,l,_⟩ := (k z).mp hz
    exact ⟨i,j,hi,hj,l⟩
  · intro i j
    constructor
    · rintro ⟨z,hz,e⟩
      obtain ⟨_,u,v,m,n,l,d⟩ := (k z).mp hz
      obtain ⟨rfl,rfl⟩ := pairInj e l
      exact ⟨m,n,d⟩
    · rintro ⟨m,n,d⟩
      obtain ⟨z,hz⟩ := pairExists H i j
      refine ⟨z,(k z).mpr ⟨?_,i,j,m,n,hz,d⟩,hz⟩
      obtain ⟨u,v,g,h,f⟩ := hz
      apply (hb z).mpr
      intro x hx
      apply (ha x).mpr
      intro y hy
      rcases (f x).mp hx with e|e
      · subst x
        rcases (g y).mp hy with e|e <;> exact e.symm ▸ m
      · subst x
        rcases (h y).mp hy with e|e
        · exact e.symm ▸ m
        · exact e.symm ▸ n

/-- Internal discrepancy set and a minimal bad node.
The same argument works when the second evaluation was obtained
on a smaller presentation whose input tests agree at x'. -/
theorem evalAgreement (H : ZF V) {w B B' E L x x' s t : V}
    (e : Matrix w E) (l : Matrix w L) (wf : Founded w E)
    (a : Eval w B E L x s) (b : Eval w B' E L x' t)
    (agree : ∀ i, i ∈ w → (row B i x ↔ row B' i x')) : s = t := by
  obtain ⟨D,h⟩ := sep H w (fun n => ¬ (n ∈ s ↔ n ∈ t))
    (.imp (iffF (.mem 0 1) (.mem 0 2)) .bot) (push s fun _ => t)
    (by intro; simp only [sat,iffS,push,Not])
  have v : void D := by
    apply Classical.byContradiction
    intro nv
    obtain ⟨n,hn,k⟩ := wf D (fun i hi => ((h i).mp hi).1) nv
    obtain ⟨nw,bad⟩ := (h n).mp hn
    apply bad
    refine (a.2 n nw).trans (Iff.trans ?_ (b.2 n nw).symm)
    refine and_congr (not_congr (exists_congr fun i => and_congr_right fun u =>
      agree i (matrixType l u).2)) (not_congr (exists_congr fun j => and_congr_right fun u => ?_))
    exact Classical.byContradiction fun d => k j u ((h j).mpr ⟨(matrixType e u).2,d⟩)
  apply ext H
  intro n
  by_cases nw : n ∈ w
  · exact Classical.byContradiction fun bad => v n ((h n).mpr ⟨nw,bad⟩)
  · exact ⟨fun m => (nw (a.1 n m)).elim,fun m => (nw (b.1 n m)).elim⟩

def ContinuousOn (w B B' f : V) := ∀ x y k, val f x y → k ∈ w → row B' k y →
  ∃ i, i ∈ w ∧ row B i x ∧ ∀ u v, val f u v → row B i u → row B' k v

/-- Produce one internal real (a subset of ω × ω) for the continuous
postprocessing on the image of r. No sequence of neighborhood choices. -/
theorem borelPost (H : ZF V) {w B T T' r f g : V} (hr : Borel w B T r)
    (hc : ContinuousOn w T T' f)
    (hg : ∀ x z, val g x z → ∃ y, val r x y ∧ val f y z) : Borel w B T' g := by
  obtain ⟨E,L,M,e,l,m,wf,ev⟩ := hr
  let O := fun k i : V => ∀ u v, val f u v → row T i u → row T' k v
  let D := fun k n : V => ∃ i, val M i n ∧ O k i
  obtain ⟨N,hN,d⟩ := matrixSet H w D
    (ex (ex (both (.mem 1 3) (both (.mem 0 3) (both (pairF 2 1 0)
      (ex (both (valF 5 0 1) (.all (.all (.imp (valF 8 1 0)
        (.imp (rowF 9 2 1) (rowF 10 4 0))))))))))))
    (push w (push M (push f (push T fun _ => T'))))
    (by intro; simp only [D,O,exS,andS,pairS,valS,rowS,sat,push])
  refine ⟨E,L,N,e,l,hN,wf,?_⟩
  intro x z h
  obtain ⟨y,p,q⟩ := hg x z h
  obtain ⟨t,a,b⟩ := ev x y p
  refine ⟨t,a,?_⟩
  intro k hk
  constructor
  · intro hz
    obtain ⟨i,hi,hy,o⟩ := hc y z k q hk hz
    obtain ⟨n,hn,u,v⟩ := (b i hi).mp hy
    exact ⟨n,hn,(d k n).mpr ⟨hk,hn,i,u,o⟩,v⟩
  · rintro ⟨n,hn,u,v⟩
    obtain ⟨_,_,i,p',o⟩ := (d k n).mp u
    exact o y z q ((b i (matrixType m p').1).mpr ⟨n,hn,p',v⟩)

def Core (w X B D : V) := sub D X ∧ ∃ U, graph U (el w) (fun A => sub A X) ∧
  (∀ k, k ∈ w →
    (∀ x, row U k x → ∃ i, i ∈ w ∧ row B i x ∧ ∀ y, row B i y → row U k y) ∧
    (∀ i, i ∈ w → (∃ x, row B i x) → ∃ x, row B i x ∧ row U k x)) ∧
  ∀ x, x ∈ D ↔ x ∈ X ∧ ∀ k, k ∈ w → row U k x

end IU4101
