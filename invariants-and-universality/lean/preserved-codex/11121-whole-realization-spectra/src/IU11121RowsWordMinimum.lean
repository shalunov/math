import IU11121RowsPositiveTrials
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

def LegalWords (V : ZFCModel.{0}) (N E : V.obj) :=
  ∀ w x i, V.mem i V.omega → V.Map x i V.omega → V.atPair E w x → DigitWord V N i x

def Resolves (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N E i w : V.obj) :=
  ∀ u v, InternalTree.Condition V.toSets κ Φ N u → InternalTree.Refines V.toSets u w →
    V.Map v i V.omega → V.atPair E w v → V.atPair E u v

theorem dResolves (std : StandardApp V) (κ : Measured.Kind) (Φ N E i w : Nat) :
    V.D (fun z => Resolves V κ (z Φ) (z N) (z E) (z i) (z w)) := by
  unfold Resolves
  repeat' first | apply codeCondition std | apply codeRefines std | apply liftgraph |
    apply D.every | apply D.atPair | apply D.imp | apply tIndex | apply tOmega

theorem resolve_words (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (stable : StableWords V κ Φ N E) (legal : LegalWords V N E)
    (mi : V.mem i V.omega) (cp : InternalTree.Condition V.toSets κ Φ N p) :
    ∃ w, InternalTree.Condition V.toSets κ Φ N w ∧ InternalTree.Refines V.toSets w p ∧
      Resolves V κ Φ N E i w := by
  obtain ⟨X,box,fin⟩ := digit_box std sc (a:=⟨i,mi⟩) V.empty V.empty
  obtain ⟨A,cut⟩ := V.cut V.omega (push Φ (push N (push p (push X (V.env E)))))
    (fun z => ∃ q Y, InternalTree.Condition V.toSets κ (z 1) (z 2) q ∧
      InternalTree.Refines V.toSets q (z 3) ∧
      (∀ x, V.mem x Y ↔ V.mem x (z 4) ∧ V.atPair (z 5) q x) ∧ V.Equinum Y (z 0))
    (by repeat' first | apply codeCondition std | apply codeRefines std | apply D.equi | apply D.some | apply D.both | apply D.every | apply D.iff | apply D.atom | apply D.atPair)
  have row (q : V.obj) : ∃ Y, (∀ x, V.mem x Y ↔ V.mem x X ∧ V.atPair E q x) ∧ FiniteSet V Y := by
    obtain ⟨Y,rd⟩ := V.cut X (push E (V.env q)) (fun z => V.atPair (z 1) (z 2) (z 0)) (by sets16410)
    exact ⟨Y,rd,fin_sub fin (fun _ m => ((rd _).mp m).1)⟩
  obtain ⟨B,rb,fb⟩ := row p
  have mb := (cut _).mpr ⟨(size_spec fb).1,p,B,cp,InternalTree.refl _ _,rb,(size_spec fb).2⟩
  obtain ⟨n,mn,minimal⟩ := V.laws.foundation A (nonempty_set mb)
  obtain ⟨nn,w,Y,cw,wp,rd,eq⟩ := (cut _).mp mn
  have fy : FiniteSet V Y := ⟨n,nn,eq⟩
  refine ⟨w,cw,wp,?_⟩
  intro u v cu uw mv ev
  by_contra no
  obtain ⟨H,rh,fh⟩ := row u
  have mem := (cut _).mpr ⟨(size_spec fh).1,u,H,cu,InternalTree.trans _ uw wp,rh,(size_spec fh).2⟩
  have sub : V.sub H Y := by
    intro x mx
    obtain ⟨m,ex⟩ := (rh _).mp mx
    exact (rd _).mpr ⟨m,stable _ _ _ cw cu uw ex⟩
  have dx := legal w v i mi mv ev
  have vx := (box v).mpr ⟨mv,dx.2,fun _ m => (V.laws.empty_spec _ m).elim⟩
  have lt := strict_subset fy sub ((rd v).mpr ⟨vx,ev⟩) (fun m => no ((rh _).mp m).2)
  have l := ProductSpace.N.lt.mp lt
  rw [show (number V Y).val = n from count_eq_num fy nn eq] at l
  exact minimal _ l mem

end
end IU11121.Spectra.FreshRows
