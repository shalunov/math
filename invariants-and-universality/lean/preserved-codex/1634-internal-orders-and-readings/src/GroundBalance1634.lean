import InternalSystems1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative

/- Internal Cantor–Schröder–Bernstein. The closure set and the
resulting bijection are built by separation in the same space. -/
variable {A : Type (u+1)} {e : Env M A} (U : Space M)
    {x y f g b : A → ZFSet.{u}}

def Invariant (X Y f g b : ZFSet.{u}) :=
  ∀ x ∈ X, (¬ ∃ y ∈ Y, pair y x ∈ g) ∨
    (∃ u ∈ b, ∃ v ∈ Y, pair u v ∈ f ∧ pair v x ∈ g) → x ∈ b

def invTest (hx : Slot e x) (hy : Slot e y) (hf : Slot e f) (hg : Slot e g) (hb : Slot e b) :
    Test e (fun w => Invariant (x w) (y w) (f w) (g w) (b w)) :=
  Test.every U hx (((Test.someIn U hy.up (Test.edge U Slot.new Slot.new.up hg.up.up)).not.or
    (Test.someIn U hb.up (Test.someIn U hy.up.up
      ((Test.edge U Slot.new.up Slot.new hf.up.up.up).and
        (Test.edge U Slot.new Slot.new.up.up hg.up.up.up))))).imp
    (Test.mem Slot.new hb.up))

variable {X Y F G B : ZFSet.{u}}

include U in
theorem closure_set (hx : X ∈ M) (hy : Y ∈ M) (hf : F ∈ M) (hg : G ∈ M) :
    ∃ B ∈ M, B ⊆ X ∧ Invariant X Y F G B ∧
      ∀ x ∈ B, (¬ ∃ y ∈ Y, pair y x ∈ G) ∨
        (∃ u ∈ B, ∃ v ∈ Y, pair u v ∈ F ∧ pair v x ∈ G) := by
  have w := ((two hf hg).cons hy).cons hx
  obtain ⟨B,hB,h⟩ := select U hx w (Test.all
    ((invTest U (parameter w 0).up (parameter w 1).up (parameter w 2).up (parameter w 3).up
      Slot.new).imp (Test.mem input.up Slot.new)))
  have sub : B ⊆ X := fun t ht => ((h t).mp ht).1
  have inv : Invariant X Y F G B := by
    intro x hx k
    refine (h _).mpr ⟨hx,fun b hb l => l _ hx ?_⟩
    rcases k with k|⟨u,hu,v,hv,m⟩
    · exact .inl k
    exact .inr ⟨u,((h u).mp hu).2 b hb l,v,hv,m⟩
  refine ⟨B,hB,sub,inv,?_⟩
  intro x hx'
  by_contra bad
  have v := two (U.down hx (sub hx')) hf
  obtain ⟨C,hC,l⟩ := select U hB v (Test.eq input (parameter v 0)).not
  have c : Invariant X Y F G C := by
    intro y hy t
    have q : (¬ ∃ z ∈ Y, pair z y ∈ G) ∨
        (∃ u ∈ B, ∃ v ∈ Y, pair u v ∈ F ∧ pair v y ∈ G) := by
      rcases t with t|⟨u,hu,z⟩
      · exact .inl t
      exact .inr ⟨u,((l u).mp hu).1,z⟩
    exact (l y).mpr ⟨inv y hy q,fun eq => bad ((show y = x from eq) ▸ q)⟩
  exact ((l _).mp (((h _).mp hx').2 C hC c)).2 rfl

def ChoiceEdge (B F G x y : ZFSet.{u}) :=
  (x ∈ B ∧ pair x y ∈ F) ∨ (x ∉ B ∧ pair y x ∈ G)

include U in
theorem balance_graph (hx : X ∈ M) (hy : Y ∈ M) (hf : F ∈ M) (hg : G ∈ M) (hb : B ∈ M) :
    relation X Y (ChoiceEdge B F G) ∈ M := by
  have w := (two hf hg).cons hb
  have v := (w.cons hy).cons hx
  exact relation_mem U hx hy w
    (((Test.mem Slot.new.up (parameter v 2).up.up).and
      (Test.edge U Slot.new.up Slot.new (parameter v 3).up.up)).or
      ((Test.mem Slot.new.up (parameter v 2).up.up).not.and
        (Test.edge U Slot.new Slot.new.up (parameter v 4).up.up)))



include U in
theorem internal_balance (hx : X ∈ M) (hy : Y ∈ M)
    (k : Below M X Y) (l : Below M Y X) : EqualSize M X Y := by
  obtain ⟨F,hf,a⟩ := k
  obtain ⟨G,hg,b⟩ := l
  obtain ⟨B,hb,sub,inv,back⟩ := closure_set U hx hy hf hg
  let D := relation X Y (ChoiceEdge B F G)
  have clash {x y z} (u : x ∈ B) (v : pair x z ∈ F) (w : y ∉ B) (t : pair z y ∈ G) :
      False := by
    obtain ⟨hz,h⟩ := pair_mem_prod.mp (b.1.1 t)
    exact w (inv _ h (.inr ⟨_,u,_,hz,v,t⟩))
  have uniq {x y z} (e : pair x y ∈ D) (f : pair x z ∈ D) : y = z := by
    rcases (rel_mem.mp e).2.2 with ⟨h,t⟩|⟨h,t⟩ <;>
      rcases (rel_mem.mp f).2.2 with ⟨h',t'⟩|⟨h',t'⟩
    · exact func_single a.1 t t'
    · exact (h' h).elim
    · exact (h h').elim
    exact b.2 _ _ _ t t'
  refine ⟨D,balance_graph U hx hy hf hg hb,⟨⟨fun _ t => (mem_sep.mp t).1,?_⟩,?_⟩,?_⟩
  · intro x u
    by_cases r : x ∈ B
    · obtain ⟨y,m,_⟩ := a.1.2 x u
      have t : pair x y ∈ D :=
        rel_mem.mpr ⟨u,(pair_mem_prod.mp (a.1.1 m)).2,.inl ⟨r,m⟩⟩
      exact ⟨y,t,fun _ z => uniq z t⟩
    obtain ⟨y,hy',e⟩ := Classical.byContradiction (fun v => r (inv x u (.inl v)))
    have t : pair x y ∈ D := rel_mem.mpr ⟨u,hy',.inr ⟨r,e⟩⟩
    exact ⟨y,t,fun _ z => uniq z t⟩
  · intro x y z e f
    rcases (rel_mem.mp e).2.2 with ⟨h,t⟩|⟨h,t⟩ <;>
      rcases (rel_mem.mp f).2.2 with ⟨h',t'⟩|⟨h',t'⟩
    · exact a.2 _ _ _ t t'
    · exact (clash h t h' t').elim
    · exact (clash h' t' h t).elim
    exact func_single b.1 t t'
  intro y v
  obtain ⟨x,t,_⟩ := b.1.2 y v
  have u := (pair_mem_prod.mp (b.1.1 t)).2
  by_cases r : x ∈ B
  · rcases back x r with k|⟨i,hi,j,_,q,e⟩
    · exact (k ⟨_,v,t⟩).elim
    have eq := b.2 _ _ _ e t
    subst j
    exact ⟨i,sub hi,rel_mem.mpr ⟨sub hi,v,.inl ⟨hi,q⟩⟩⟩
  exact ⟨x,u,rel_mem.mpr ⟨u,v,.inr ⟨r,t⟩⟩⟩


end IU1634.Internal
