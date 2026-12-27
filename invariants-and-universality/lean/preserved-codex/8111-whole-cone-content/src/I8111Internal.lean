import I8111Predicate

/-! Separate the hereditary class in the model. Quantifiers range over all set alphabets, projections, strategies and internally coded paths. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T T₀ T₁ : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}

variable {R S₀ S₁ : Γ → Tree M}


def OpensOver (T : Tree M) (G H P : M.obj) :=
  OpenOn T (fun p => M.mem (project M H (project M G p)) P)

theorem TV.opens (a : TV C R) (x : V C u) (y : V C v) (z : V C d) :
    D C (fun i => OpensOver (R i) (u i) (v i) (d i)) := by
  let p := V.last C
  let m := Num.norm (V.last C.up)
  let q := V.last C.up.up
  apply D.all
  apply D.imp (a.up.path p)
  apply D.imp ((projectedD y.up (projectedD x.up p)).mem z.up)
  apply D.exN
  apply D.all
  apply D.imp (a.up.up.up.path q)
  exact ((cutD p.up.up m.up).eq (cutD q m.up)).imp
    ((projectedD y.up.up.up (projectedD x.up.up.up q)).mem z.up.up.up)

theorem TV.resolves (a : TV C R) (x : V C u) (y : V C v) :
    D C (fun i => Resoluble (R i) (fun p => M.mem (project M (u i) p) (v i))) := by
  apply D.allN
  apply exTree
  let z := unpackD (V.last C.up)
  let n := (Num.norm (V.last C)).up
  let w := V.last C.up.up
  have j := (z.up.certified a.up.up.up w n.up).and
    (z.up.opens (IU8111.fstD w) x.up.up.up y.up.up.up)
  apply (D.ex (r:=fun i h => ValidAtLevel (unpack M i.2) (R i.1.1) (asN M i.1.2) h ∧
    OpensOver (unpack M i.2) (firstObj M h) (u i.1.1) (v i.1.1)) j).congr
  intro i
  constructor
  · rintro ⟨h,t,b⟩
    obtain ⟨d,rfl,m⟩ := (valid_level _ _ _ _).mp t
    rw [d.unpack.1] at b
    exact ⟨d,m,b⟩
  rintro ⟨d,m,b⟩
  exact ⟨d.code,(valid_level _ _ _ _).mpr ⟨d,rfl,m⟩,by rw [d.unpack.1]; exact b⟩

theorem goodD (T : Tree M) (x : V C u) : D C (fun i => Good T (u i)) := by
  apply allTree
  let t := (unpackD (V.last C)).up
  apply D.all
  exact (t.projection (TV.fixed T) (V.last _)).imp (t.resolves (V.last _) x.up.up)

def bank (T : Tree M) := Chart.part M (M.power (paths T)) (Good T)

theorem mem_bank (T : Tree M) (P : M.obj) :
    M.mem P (bank T) ↔ M.sub P (paths T) ∧ Good T P := by
  rw [bank,Chart.part_spec (goodD T (V.root M)),M.power_spec]

end IU8111DC.TreeGame.Challenge
