import IU13BMountTruthPair
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace Calculus
open HullCode
variable {f h b c d t' I' T' : M.obj}

def Label (M : ZFCModel.{0}) (n i j h : M.obj) :=
  M.ordered n (M.ordered i (M.ordered j h))

def Parameters (M : ZFCModel.{0}) (S : M.obj) :=
  M.ordered S (M.ordered (num M 0) (num M 1))

def Composite (M : ZFCModel.{0}) (n A V i h D F E : M.obj) :=
  (i = n ∧ h = num M 0 ∧ minus M V D E) ∨
  (i = n ∧ h = num M 1 ∧ meet M D F E) ∨
  (M.mem i n ∧ h = num M 0 ∧ project M n A D i E)

def Step (M : ZFCModel.{0}) (n A V i j h s E : M.obj) :=
  (M.mem i n ∧ M.mem j n ∧ s = M.empty ∧
    ((h = num M 0 ∧ atom M V E i j True) ∨ (h = num M 1 ∧ atom M V E i j False))) ∨
  (j = n ∧ ∃ D F, M.sub D V ∧ M.sub F V ∧
    s = two M (M.ordered n D) (M.ordered n F) ∧ Composite M n A V i h D F E)

theorem label_inj {n' i' j' h' : M.obj} (e : Label M n i j h = Label M n' i' j' h') :
    n = n' ∧ i = i' ∧ j = j' ∧ h = h' := by
  obtain ⟨x,y⟩ := ordered_inj (M := M) e
  obtain ⟨u,v⟩ := ordered_inj (M := M) y
  exact ⟨x,u,ordered_inj (M := M) v⟩

theorem Composite.unique (a : Composite M n A V i h D F E) (b : Composite M n A V i h D F G) :
    E = G := by
  have one := num_ne M (show 0 ≠ 1 by decide)
  have z := not_self M n
  rcases a with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩ <;>
    rcases b with ⟨r,t,q⟩|⟨r,t,q⟩|⟨r,t,q⟩
  · exact M.laws.ext _ _ fun x => (w _).trans (q _).symm
  · exact (one (v.symm.trans t)).elim
  · exact (z (u ▸ r)).elim
  · exact (one (t.symm.trans v)).elim
  · exact M.laws.ext _ _ fun x => (w _).trans (q _).symm
  · exact (z (u ▸ r)).elim
  · exact (z (r ▸ u)).elim
  · exact (z (r ▸ u)).elim
  exact M.laws.ext _ _ fun x => (w _).trans (q _).symm

theorem Step.unique (a : Step M n A V i j h s E) (b : Step M n A V i j h s G) : E = G := by
  have one := num_ne M (show 0 ≠ 1 by decide)
  rcases a with ⟨_,_,e,p⟩ | ⟨_,D,F,_,_,e,p⟩ <;>
    rcases b with ⟨_,_,f,q⟩ | ⟨_,D',F',_,_,f,q⟩
  · rcases p with ⟨v,w⟩|⟨v,w⟩ <;> rcases q with ⟨t,u⟩|⟨t,u⟩
    · exact M.laws.ext _ _ fun x => (w _).trans (u _).symm
    · exact (one (v.symm.trans t)).elim
    · exact (one (t.symm.trans v)).elim
    exact M.laws.ext _ _ fun x => (w _).trans (u _).symm
  · exact (two_ne (f.symm.trans e)).elim
  · exact (two_ne (e.symm.trans f)).elim
  obtain ⟨x,y⟩ := two_inj (e.symm.trans f)
  have u := (ordered_inj (M := M) x).2
  have v := (ordered_inj (M := M) y).2
  subst D' F'
  exact p.unique q
end Calculus
end IU13B1.Neeman
