import RelayScalarTwoSourceElementaryNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

def ScalarTestIn (M : ZFCModel.{0}) (X D f g R : M.obj) (b : Bool) :=
  ∀ x, M.mem x X → (M.mem x R ↔ M.mem x D ∧
    ∃ a, M.mem a X ∧ ∃ z, M.mem z X ∧ graphIn M X f x a ∧ graphIn M X g x z ∧ testAt M b a z)

private theorem scalar_test_in_adm (M : ZFCModel.{0}) (b : Bool) :
    Adm M (fun X q => ScalarTestIn M X (q 0) (q 1) (q 2) (q 3) b) := by
  have f := graphIn_adm_wide M 16 1 4 5 (by decide) (by decide) (by decide)
  have g := graphIn_adm_wide M 16 2 4 6 (by decide) (by decide) (by decide)
  have a : Adm M (fun _ z => testAt M b (z 5) (z 6)) := by
    cases b
    · exact Emb.member M 5 6
    · exact Emb.equal M 5 6
  refine (((Emb.member M 4 3).iff
    ((Emb.member M 4 0).and ((f.and (g.and a)).some 6 |>.some 5))).all 4).congr ?_
  intro X s
  simp (disch := decide) only [ScalarTestIn, Function.update_self, Function.update_of_ne]

private theorem scalar_test_in_iff {X D f g R A : M.obj} {b : Bool}
    (tx : M.isTrans X) (dx : M.mem D X) (fx : M.mem f X) (gx : M.mem g X)
    (rx : M.mem R X) (fm : M.Map f D A) (gm : M.Map g D A) :
    ScalarTestIn M X D f g R b ↔ SeedTest M D R (fun x => testAt M b (M.app f x) (M.app g x)) := by
  constructor
  · intro h x
    constructor
    · intro xr
      have xx := tx _ rx _ xr
      obtain ⟨xd,a,ax,z,zx,xa,xz,t⟩ := (h _ xx).mp xr
      rw [← map_at fm ((graphIn_iff tx fx xx ax).mp xa),← map_at gm ((graphIn_iff tx gx xx zx).mp xz)] at t
      exact ⟨xd,t⟩
    · rintro ⟨xd,t⟩
      have xx := tx _ dx _ xd
      have fa := (fm.2 _ xd).2
      have gz := (gm.2 _ xd).2
      have ax := Emb.edge_mem tx fx fa
      have zx := Emb.edge_mem tx gx gz
      exact (h _ xx).mpr ⟨xd,_,ax,_,zx,(graphIn_iff tx fx xx ax).mpr fa,(graphIn_iff tx gx xx zx).mpr gz,t⟩
  · intro h x xx
    constructor
    · intro xr
      obtain ⟨xd,t⟩ := (h _).mp xr
      have fa := (fm.2 _ xd).2
      have gz := (gm.2 _ xd).2
      have ax := Emb.edge_mem tx fx fa
      have zx := Emb.edge_mem tx gx gz
      exact ⟨xd,_,ax,_,zx,(graphIn_iff tx fx xx ax).mpr fa,(graphIn_iff tx gx xx zx).mpr gz,t⟩
    · rintro ⟨xd,a,ax,z,zx,xa,xz,t⟩
      rw [← map_at fm ((graphIn_iff tx fx xx ax).mp xa),← map_at gm ((graphIn_iff tx gx xx zx).mp xz)] at t
      exact (h _).mpr ⟨xd,t⟩

theorem scalar_two_source_mod_test {κ H X' Y Y' p q D A F f g : M.obj}
    (h : Inaccessible M κ) (v : levels M κ H)
    (pre : Elementary M (M.app H κ) X' p) (xt' : M.isTrans X')
    (issuer : Elementary M Y Y' q) (yt : M.isTrans Y)
    (dx : M.mem D (M.app H κ)) (ax : M.mem A (M.app H κ)) (dy : M.mem (M.power D) Y)
    (fy : M.mem F Y) (fx : M.mem f (M.app H κ)) (gx : M.mem g (M.app H κ))
    (fm : M.Map f D A) (gm : M.Map g D A)
    (agree : ∀ R, M.sub R D → M.app p R = M.app q R) (b : Bool) :
    modSeed M D F f g b ↔ modSeed M (M.app p D) (M.app q F) (M.app p f) (M.app p g) b := by
  obtain ⟨R,r⟩ := actual_seed_atomic_test fm gm b
  have rsub : M.sub R D := fun x xx => ((r _).mp xx).1
  have rx := rank_subset_mem v dx rsub
  have ry := yt _ dy _ ((M.laws.power_spec _ _).mpr rsub)
  have tx := v.trans h.1.1 (at_top _ _)
  have h := (scalar_test_in_iff tx dx fx gx rx fm gm).mpr r
  let args := push D (push f (push g (M.env R)))
  have inside : ∀ i, i < 4 → M.mem (args i) (M.app H κ) := by
    intro i ii
    have z : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases z with rfl|rfl|rfl|rfl
    · exact dx
    · exact fx
    · exact gx
    · exact rx
  have move : ScalarTestIn M X' (M.app p D) (M.app p f) (M.app p g) (M.app p R) b :=
    (elementary_transfer_parameters pre (scalar_test_in_adm M b) 4 args rx inside).mp h
  have fm' := elementary_literal_map_image pre tx xt' dx ax fx fm
  have gm' := elementary_literal_map_image pre tx xt' dx ax gx gm
  have rr := (scalar_test_in_iff xt' (pre.1.2 _ dx).1 (pre.1.2 _ fx).1 (pre.1.2 _ gx).1
    (pre.1.2 _ rx).1 fm' gm').mp move
  exact (seed_accepted_iff_of_test r).trans
    (((issuer.mem_iff ry fy).symm.trans (by rw [agree _ rsub])).trans
      (seed_accepted_iff_of_test rr).symm)

end IU13B2.Dyadic.InternalTree.Loom.RankSets
