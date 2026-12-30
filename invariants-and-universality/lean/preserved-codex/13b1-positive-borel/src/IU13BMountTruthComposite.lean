import IU13BMountTruthSome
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

def CompositeIn (M : ZFCModel.{0}) (P z w n V i h D F E : M.obj) :=
  (i = n ∧ h = z ∧ ReadSet M P V E (fun s => ¬ M.mem s D)) ∨
  (i = n ∧ h = w ∧ ReadSet M P D E (fun s => M.mem s F)) ∨
  (M.mem i n ∧ h = z ∧ ReadSet M P V E (AnyRow M P D i))

theorem composite_iff (p : M.isTrans P) (vp : M.mem V P) (ep : M.mem E P)
    (c : codes M n A V) (dp : M.mem D P) (d : M.sub D V) :
    CompositeIn M P (num M 0) (num M 1) n V i h D F E ↔ Composite M n A V i h D F E := by
  have m : ReadSet M P V E (fun s => ¬ M.mem s D) ↔ minus M V D E := read_iff p vp ep (fun _ _ => Iff.rfl)
  have g : ReadSet M P D E (fun s => M.mem s F) ↔ meet M D F E := read_iff p dp ep (fun _ _ => Iff.rfl)
  unfold CompositeIn Composite
  rw [m,g,anyRow_iff p vp ep c d]

def TwoIn (M : ZFCModel.{0}) (P z w n D F s : M.obj) :=
  ∃ a, M.mem a P ∧ ∃ b, M.mem b P ∧ ∃ u, M.mem u P ∧ ∃ v, M.mem v P ∧
    OrderedIn M P a n D ∧ OrderedIn M P b n F ∧ OrderedIn M P u z a ∧ OrderedIn M P v w b ∧
      IsPair M P u v s

theorem two_iff (p : M.isTrans P) (np : M.mem n P) (zp : M.mem (num M 0) P)
    (wp : M.mem (num M 1) P) (sp : M.mem s P) :
    (M.mem D P ∧ M.mem F P ∧ TwoIn M P (num M 0) (num M 1) n D F s) ↔
      s = two M (M.ordered n D) (M.ordered n F) := by
  constructor
  · rintro ⟨d,f,a,x,b,y,u,k,v,l,g,r,t,j,e⟩
    rw [(isPair_iff p k l sp).mp e,(ordered_in_iff p k zp x).mp t,
      (ordered_in_iff p l wp y).mp j,(ordered_in_iff p x np d).mp g,(ordered_in_iff p y np f).mp r]
    rfl
  rintro rfl
  have u := p _ sp _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  have v := p _ sp _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  have a := (components p u).2
  have b := (components p v).2
  have d := (components p a).2
  have f := (components p b).2
  exact ⟨d,f,_,a,_,b,_,u,_,v,(ordered_in_iff p a np d).mpr rfl,(ordered_in_iff p b np f).mpr rfl,
    (ordered_in_iff p u zp a).mpr rfl,(ordered_in_iff p v wp b).mpr rfl,(isPair_iff p u v sp).mpr rfl⟩
end Calculus
end IU13B1.Neeman
