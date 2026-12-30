import IU13BMountRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}

def RecordAt (M : ZFCModel.{0}) (X K n A B : M.obj) :=
  ∃ p, M.mem p X ∧ OrderedIn M X p n A ∧ graphIn M X K p B

theorem arg_left {P x y : M.obj} (tr : M.isTrans X) (px : M.mem P X) (e : M.atPair P x y) :
    M.mem x X := by
  have h := tr _ (tr _ px _ e) (M.pair x y) ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact tr _ h _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl))

theorem record_at (h : FiniteCore M X) (kx : M.mem K X)
    (e : M.atPair K (M.ordered n A) B) :
    M.mem A X ∧ M.mem B X ∧ RecordAt M X K n A B := by
  have p := arg_left h.trans kx e
  have b := edge_mem h.trans kx e
  have w := h.trans _ p (M.pair n A) ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  have a := h.trans _ w _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  have v := h.trans _ w _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  exact ⟨a,b,_,p,(ordered_in_iff h.trans p v a).mpr rfl,(graphIn_iff h.trans kx p b).mpr e⟩

theorem RecordAt.read (r : RecordAt M X K n A B) (h : FiniteCore M X) (kx : M.mem K X)
    (nx : M.mem n X) (ax : M.mem A X) (bx : M.mem B X) : M.atPair K (M.ordered n A) B := by
  obtain ⟨p,u,o,v⟩ := r
  rw [←(ordered_in_iff h.trans u nx ax).mp o]
  exact (graphIn_iff h.trans kx u bx).mp v

def TwoBack (M : ZFCModel.{0}) (X w n : M.obj) :=
  ∃ i, M.mem i X ∧ M.mem i w ∧ ∃ j, M.mem j X ∧ Following M X i j ∧ Following M X j n

theorem back_iff (h : FiniteCore M X) (nw : M.mem n M.omega) :
    TwoBack M X M.omega n ↔ ∃ i, M.mem i M.omega ∧ n = M.succ (M.succ i) := by
  have nx := h.trans _ h.nat _ nw
  constructor
  · rintro ⟨i,a,b,j,c,u,v⟩
    exact ⟨i,b,((following_iff h.trans c nx).mp v).trans
      (congrArg M.succ ((following_iff h.trans a c).mp u))⟩
  rintro ⟨i,iw,rfl⟩
  have ix := h.trans _ h.nat _ iw
  have jx := h.trans _ h.nat _ (M.laws.infinity.1.2 _ iw)
  exact ⟨_,ix,iw,_,jx,(following_iff h.trans ix jx).mpr rfl,(following_iff h.trans jx nx).mpr rfl⟩

theorem actual_last_two (M : ZFCModel.{0}) (κ i S : M.obj) :
    ∃ A, LastTwo M κ i S A := by
  obtain ⟨U,u⟩ := M.map_space (M.succ (M.succ i)) κ
  obtain ⟨A,a⟩ := M.cut U (push i (push (M.succ i) (M.env S)))
    (fun z => ∃ x y, M.atPair (z 0) (z 2) x ∧ M.atPair (z 0) (z 1) y ∧ M.atPair (z 3) x y)
    (by sets16410)
  exact ⟨A,fun t => (a t).trans (and_congr (u t) Iff.rfl)⟩
end IU13B1.Neeman
