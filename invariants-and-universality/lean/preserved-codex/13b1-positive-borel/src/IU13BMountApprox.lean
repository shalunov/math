import IU13BMountEdges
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

def Approx (M : ZFCModel.{0}) (μ I : M.obj) :=
  ∀ x y, M.atPair I x y →
    (∀ z, M.atPair μ z x → ∃ d, M.atPair I z d ∧ M.mem d y) ∧
    ∀ d, M.mem d y → ∃ z, M.atPair μ z x ∧ M.atPair I z d

def ApproxIn (M : ZFCModel.{0}) (Y μ I : M.obj) :=
  ∀ x, M.mem x Y → ∀ y, M.mem y Y → graphIn M Y I x y →
    (∀ z, M.mem z Y → graphIn M Y μ z x → ∃ d, M.mem d Y ∧ graphIn M Y I z d ∧ M.mem d y) ∧
    ∀ d, M.mem d Y → M.mem d y → ∃ z, M.mem z Y ∧ graphIn M Y μ z x ∧ graphIn M Y I z d

theorem approx_iff (t : M.isTrans Y) (my : M.mem μ Y) (iy : M.mem I Y) :
    ApproxIn M Y μ I ↔ Approx M μ I := by
  constructor
  · intro a x y h
    have u := arg_left t iy h
    have v := edge_mem t iy h
    obtain ⟨p,q⟩ := a _ u _ v ((graphIn_iff t iy u v).mpr h)
    constructor
    · intro z zx
      have w := arg_left t my zx
      obtain ⟨d,b,i,r⟩ := p _ w ((graphIn_iff t my w u).mpr zx)
      exact ⟨_,(graphIn_iff t iy w b).mp i,r⟩
    intro d dy
    have b := t _ v _ dy
    obtain ⟨z,w,i,r⟩ := q _ b dy
    exact ⟨z,(graphIn_iff t my w u).mp i,(graphIn_iff t iy w b).mp r⟩
  intro a x u y v h
  obtain ⟨p,q⟩ := a _ _ ((graphIn_iff t iy u v).mp h)
  constructor
  · intro z w e
    obtain ⟨d,i,r⟩ := p _ ((graphIn_iff t my w u).mp e)
    have b := t _ v _ r
    exact ⟨d,b,(graphIn_iff t iy w b).mpr i,r⟩
  intro d b dy
  obtain ⟨z,i,r⟩ := q _ dy
  have w := arg_left t my i
  exact ⟨z,w,(graphIn_iff t my w u).mpr i,(graphIn_iff t iy w b).mpr r⟩

theorem approx_adm (M : ZFCModel.{0}) :
    Adm M (fun X s => ApproxIn M X (s 3) (s 9)) := by
  have a := graphIn_adm_wide M 14 9 10 11 (by decide) (by decide) (by decide)
  have b := graphIn_adm_wide M 14 3 12 10 (by decide) (by decide) (by decide)
  have c := graphIn_adm_wide M 14 9 12 13 (by decide) (by decide) (by decide)
  have u := (b.imp ((c.and (member M 13 11)).some 13)).all 12
  have v := ((member M 13 11).imp ((b.and c).some 12)).all 13
  exact ((a.imp (u.and v)).all 11).all 10

def Seen (M : ZFCModel.{0}) (Y μ x y : M.obj) :=
  ∃ I, M.mem I Y ∧ Approx M μ I ∧ M.atPair I x y

def TraceRow (M : ZFCModel.{0}) (Y p z : M.obj) :=
  ∃ μ, M.mem μ Y ∧ ∃ b, M.mem b Y ∧ OrderedIn M Y p μ b ∧
    ∃ V, M.mem V Y ∧ ∃ J, M.mem J Y ∧ OrderedIn M Y b V J ∧
    ∃ x, M.mem x Y ∧ ∃ y, M.mem y Y ∧ OrderedIn M Y z x y ∧ M.mem x V ∧ M.mem y J ∧
    ∃ I, M.mem I Y ∧ ApproxIn M Y μ I ∧ graphIn M Y I x y

theorem trace_row_adm (M : ZFCModel.{0}) :
    Adm M (fun X s => TraceRow M X (s 2) (s 4)) := by
  have p := ordered_test M 2 3 0 (by decide) (by decide) (by decide)
  have b := ordered_test M 0 5 6 (by decide) (by decide) (by decide)
  have z := ordered_test M 4 7 8 (by decide) (by decide) (by decide)
  have i := graphIn_adm_wide M 10 9 7 8 (by decide) (by decide) (by decide)
  have a := ((approx_adm M).and i).some 9
  have r := ((z.and ((member M 7 5).and ((member M 8 6).and a))).some 8).some 7
  exact ((p.and ((b.and r).some 6 |>.some 5)).some 0).some 3
end IU13B1.Neeman
