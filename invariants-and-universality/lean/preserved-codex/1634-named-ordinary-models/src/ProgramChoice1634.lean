import GradedProgram1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (U : Space M) {X Y Z W D A B E P G K F S H I L R J Q V T C O a b c n i j k m x y z w : ZFSet.{u}}
variable (p : GateFrame M a b Y)

def PackedGate (M q W L R F : ZFSet.{u}) :=
  ∃ u ∈ M, ∃ v ∈ M, q = pair W u ∧ u = pair L v ∧ v = pair R F

def ProgramAt (M E i W L R F : ZFSet.{u}) :=
  ∃ q ∈ M, pair i q ∈ E ∧ PackedGate M q W L R F

theorem PackedGate.eq {q} (m : PackedGate M q W L R F) : q = quad W L R F := by
  obtain ⟨_,_,_,_,rfl,rfl,rfl⟩ := m
  rfl

theorem ProgramAt.unique {W' L' R' F'} (e : IsFunc omega Z E)
    (i : ProgramAt M E n W L R F) (j : ProgramAt M E n W' L' R' F') :
    W = W' ∧ L = L' ∧ R = R' ∧ F = F' := by
  obtain ⟨_,_,u,h⟩ := i
  obtain ⟨_,_,v,k⟩ := j
  have a := pair_inj.mp (h.eq.symm.trans ((func_single e u v).trans k.eq))
  have b := pair_inj.mp a.2
  exact ⟨a.1,b.1,pair_inj.mp b.2⟩

def Describes (M Y V T a Z S i q : ZFSet.{u}) :=
  ∃ W ∈ V, ∃ L ∈ V, ∃ R ∈ V, ∃ F ∈ T, PackedGate M q W L R F ∧ Graded a F W ∧
    ∃ A ∈ Z, pair i A ∈ S ∧ Evaluates Y W L R A

structure Batch (p : GateFrame M a b Y) (Z S E : ZFSet.{u}) : Prop where
  mem : E ∈ M
  assignments : IsFunc omega (catalog p.V p.T) E
  seq : IsFunc omega Z S
  codes : ∀ i ∈ omega, ∃ W ∈ p.V, ∃ L ∈ p.V, ∃ R ∈ p.V, ∃ F ∈ p.T,
    ProgramAt M E i W L R F ∧ Graded a F W ∧ ∃ A ∈ Z, pair i A ∈ S ∧ Evaluates Y W L R A

include U p in
set_option maxHeartbeats 5600000 in
theorem batch_exists (zm : Z ∈ M) (z : ∀ A ∈ Z, Programmed a Y p.V p.T A)
    (sm : S ∈ M) (s : IsFunc omega Z S) : ∃ E, Batch p Z S E := by
  have v := p.mat.1
  have t := p.ranks.1
  have u : catalog p.V p.T ∈ M := U.prod v (U.prod v (U.prod v t))
  let L := relation omega (catalog p.V p.T) (Describes M Y p.V p.T a Z S)
  have g := ((((((two v t).cons p.am).cons p.pow.1).cons p.wm).cons (U.down p.wm omega_zero)).cons
    zm).cons sm
  have k := (g.cons u).cons p.wm
  have lm : L ∈ M := relation_mem U p.wm u g (by
    unfold Describes PackedGate Graded Evaluates GateLaw
    space_def U k)
  obtain ⟨E,m,f,c⟩ := space_pick U p.wm u lm (by
    intro i n
    obtain ⟨A,j,_⟩ := s.2 i n
    have k := (pair_mem_prod.mp (s.1 j)).2
    obtain ⟨W,w,L,l,R,r,F,d,o,a⟩ := z _ k
    have y := pair_mem_prod.mpr ⟨r,d⟩
    have b := pair_mem_prod.mpr ⟨l,y⟩
    have q := pair_mem_prod.mpr ⟨w,b⟩
    exact ⟨_,q,rel_mem.mpr ⟨n,q,_,w,_,l,_,r,_,d,
      ⟨_,U.down (U.prod v (U.prod v t)) b,_,U.down (U.prod v t) y,rfl,rfl,rfl⟩,o,_,k,j,a⟩⟩)
    p.ord p.bm p.codes
  refine ⟨_,m,f,s,?_⟩
  intro i n
  obtain ⟨q,j,_⟩ := f.2 i n
  obtain ⟨_,l,_,w,_,k,_,r,_,d,o,g,b⟩ := rel_mem.mp (c j)
  exact ⟨_,w,_,k,_,r,_,d,⟨_,U.down u l,j,o⟩,g,b⟩

end IU1634.Internal
