import IU13BMountTruthSound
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

open HullCode.Book

/-- The indices are genuine members of the earlier rank cut. Their partial
evaluation graph belongs to the shifted model. Both directions use its own ω. -/
structure TruthCodes (M : ZFCModel.{0}) (P A B I : M.obj) : Prop where
  inside : M.mem I P
  typed : ∀ c n E, M.atPair I c (M.ordered n E) → M.mem c B ∧ M.mem n M.omega ∧
    M.mem E P ∧ ∀ t, M.mem t E → M.Map t n A
  single : ∀ c x y, M.atPair I c x → M.atPair I c y → x = y
  complete : ∀ n V E, M.mem n M.omega → codes M n A V →
    ((∀ R, Closed M n A A V V R → M.atPair R E E) ↔
       ∃ c, M.atPair I c (M.ordered n E))

theorem truth_codes (p : Local M P) (l : Bounds M P) (ap : M.mem A P)
    (bp : M.mem B P) (x : Stocked M X) (rc : RegularCut M X α H B)
    (wa : M.mem M.omega α) : ∃ I, TruthCodes M P A B I := by
  obtain ⟨S,w⟩ := words p l ap
  obtain ⟨W,wp,t⟩ := truth_box p l ap
  have ls := rc.lists wa x.toFragment x.lists
  have core := (rc.relative_local x.toLocal wa).toFiniteCore
  obtain ⟨K,k⟩ := w.instructions p l ap bp core wp t
  obtain ⟨I,d⟩ := book p l bp wp k.inside
  have chk := d.checked k.rule
  obtain ⟨U,_,out⟩ := d.outputs p wp
  have st := d.produces k.rule p bp wp core ls out
  refine ⟨I,d.inside,?_,fun _ _ _ a b => chk.functional rc k.rule chk a b,?_⟩
  · intro c n E u
    obtain ⟨cb,_,_,_,_,_,rfl,op,_⟩ := chk _ _ u
    obtain ⟨r,s,z,a⟩ := (k.spec _ _ _).mp op
    obtain ⟨_,_,_,_,_,nw,_,e,ep,sub,_⟩ := w.decode p ap r s z a
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact ⟨cb,nw,ep,fun v m => (w.exact_at _ nw v).mp (sub _ m)⟩
  intro n V E nw cv
  have eq : V = M.app S n := M.laws.ext _ _ fun v => (cv _).trans (w.exact_at _ nw v).symm
  subst V
  rw [← out]
  exact ⟨fun z => (generates p ap w k st nw rfl z).2.2,
    fun ev _ cl => valid p ap w k (fun _ j => d.minimal k.rule rc out j) ev cl⟩
end Calculus
end IU13B1.Neeman
