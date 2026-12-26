import IU641FOCoordinates

/-! The two surjections Q → X₁ and Q → X₃ in pure membership.
Every operation uses internal naturals. No family of quotient
representatives is selected. -/
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

def E1 (M : Model.{u}) (x y : M.obj) :=
  ∃ n : N M, ∀ j : N M, n ≤ j → read M x j.v = read M y j.v
def cls1 (M : Model.{u}) (x : M.obj) := pick M.empty (fun q => ∀ y,
  M.mem y q ↔ M.mem y (grid M) ∧ E1 M x y)
def X1 (M : Model.{u}) := pick M.empty (fun b => ∀ q,
  M.mem q b ↔ ∃ x, M.mem x (grid M) ∧ q = cls1 M x)

theorem cls1V {x : Γ → M.obj} (hx : V A x) : V A (fun a => cls1 M (x a)) := by
  unfold cls1 E1
  apply V.pick (V.const _)
  fo

theorem cls1_spec (M : Model.{u}) (x y : M.obj) :
    M.mem y (cls1 M x) ↔ M.mem y (grid M) ∧ E1 M x y := by
  apply pick_set
  exact sep (grid M) (p:=E1 M x) (by unfold E1; fo)

theorem X1_spec (M : Model.{u}) (q : M.obj) :
    M.mem q (X1 M) ↔ ∃ x, M.mem x (grid M) ∧ q = cls1 M x :=
  pick_set M (replace _ (cls1V (V.root M))) q

def Column (M : Model.{u}) (x : M.obj) (i j : N M) :=
  ∃ k : N M, ∀ m : N M, k ≤ m → M.mem (cp (cp i j) m).v x

def row (M : Model.{u}) (x : M.obj) (i : N M) :=
  pick M.empty (fun b => ∀ z, M.mem z b ↔ M.mem z M.omega ∧ Column M x i (asN M z))
def decode (M : Model.{u}) (x : M.obj) :=
  pick M.empty (IsSeq (row M x))

theorem rowV {x : Γ → M.obj} {i : Γ → N M} (hx : V A x) (hi : Num A i) :
    V A (fun a => row M (x a) (i a)) := by
  unfold row Column
  apply V.pick (V.const _)
  fd

theorem decodeV {x : Γ → M.obj} (hx : V A x) : V A (fun a => decode M (x a)) := by
  unfold decode
  apply V.pick (V.const _)
  unfold IsSeq
  repeat' first | with_reducible apply rowV | fo1

theorem row_spec (M : Model.{u}) (x : M.obj) (i : N M) (z : M.obj) :
    M.mem z (row M x i) ↔ M.mem z M.omega ∧ Column M x i (asN M z) := by
  apply pick_set
  exact sep M.omega (p:=fun z => Column M x i (asN M z)) (by unfold Column; fd)

theorem decode_spec (M : Model.{u}) (x : M.obj) : IsSeq (row M x) (decode M x) := by
  unfold decode
  apply pick_set
  exact seq_exists (rowV (V.const x) (Num.norm (V.root M)))

theorem decoded (M : Model.{u}) (x : M.obj) : M.mem (decode M x) (grid M) := by
  apply (space_spec M _ _).mpr
  refine ⟨fun z => (decode_spec M x z).trans ?_,?_⟩
  · simp only [seq_read (decode_spec M x)]
  · intro i
    rw [seq_read (decode_spec M x)]
    exact (M.power_spec _ _).mpr fun z hz => ((row_spec M x i z).mp hz).1

theorem respects {x y : M.obj} (e : E0 M x y) (i j : N M) :
    Column M x i j → Column M y i j := by
  obtain ⟨n,h⟩ := e
  rintro ⟨k,hk⟩
  rcases total k n with l|l
  · exact ⟨n,fun m hm => (h _ (ll hm (cpR _ _))).mp (hk m (ll l hm))⟩
  · exact ⟨k,fun m hm => (h _ (ll (ll (le_of_lt l) hm) (cpR _ _))).mp (hk m hm)⟩

theorem decode_eq {x y : M.obj} (e : E0 M x y) : decode M x = decode M y := by
  have h : row M x = row M y := by
    funext i
    apply M.ext
    intro z
    rw [row_spec,row_spec]
    exact and_congr_right fun _ =>
      ⟨respects e _ _,respects (E0_symm e) _ _⟩
  unfold decode
  rw [h]

theorem decode_onto {y : M.obj} (hy : M.mem y (grid M)) :
    ∃ x, M.mem x (cantor M) ∧ decode M x = y := by
  let P (z : M.obj) := M.mem (hi (lo (asN M z))).v (read M y (lo (lo (asN M z))).v)
  obtain ⟨x,hx⟩ := sep M.omega (p:=P) (by unfold P; fd)
  have mem : M.mem x (cantor M) := (M.power_spec _ _).mpr fun z h => ((hx z).mp h).1
  have e (i j m : N M) :
      M.mem (cp (cp i j) m).v x ↔ M.mem j.v (read M y i.v) := by
    rw [hx,and_iff_right (cp (cp i j) m).ok]
    unfold P
    rw [asN_v,lo_cp,hi_cp,lo_cp]
  have hr (i : N M) : row M x i = read M y i.v := by
    apply M.ext
    intro z
    rw [row_spec]
    constructor
    · rintro ⟨hz,k,h⟩
      have t := (e i _ k).mp (h k (refl _))
      have he : (asN M z).v = z := congrArg N.v (asN_v (⟨z,hz⟩ : N M))
      rwa [he] at t
    · intro h
      have hz := (M.power_spec _ _).mp (((space_spec M _ _).mp hy).2 i) z h
      refine ⟨hz,0,fun m _ => (e i _ m).mpr ?_⟩
      have he : (asN M z).v = z := congrArg N.v (asN_v (⟨z,hz⟩ : N M))
      rwa [he]
  refine ⟨x,mem,M.ext _ _ (fun z => ?_)⟩
  rw [decode_spec M x z,((space_spec M _ _).mp hy).1 z]
  simp only [hr]

def OntoGraph (M : Model.{u}) (F X Y : M.obj) :=
  (∀ z, M.mem z F → ∃ x y, z = M.ordered x y ∧ M.mem x X ∧ M.mem y Y) ∧
  (∀ x, M.mem x X → ∃ y, M.atPair F x y ∧ ∀ u, M.atPair F x u → u = y) ∧
  (∀ y, M.mem y Y → ∃ x, M.atPair F x y)

theorem project (M : Model.{u}) (c : M.obj → M.obj) (Y : M.obj)
    (hY : ∀ y, M.mem y Y ↔ ∃ x, M.mem x (grid M) ∧ y = c x)
    (hv : V (base M) (fun x => c (decode M x))) :
    ∃ F : M.obj, OntoGraph M F (Q M) Y ∧
      ∀ x, M.mem x (cantor M) → M.atPair F (cls M x) (c (decode M x)) := by
  obtain ⟨F,e⟩ := replace (cantor M) ((clsV (V.root M)).ord hv)
  have graph (x) (hx : M.mem x (cantor M)) : M.atPair F (cls M x) (c (decode M x)) :=
    (e _).mpr ⟨x,hx,rfl⟩
  refine ⟨F,⟨?_,?_,?_⟩,graph⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (e _).mp hz
    exact ⟨_,_,rfl,(Q_spec M _).mpr ⟨_,hx,rfl⟩,(hY _).mpr ⟨_,decoded M x,rfl⟩⟩
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := (Q_spec M _).mp hq
    refine ⟨_,graph _ hx,?_⟩
    intro w hw
    obtain ⟨y,hy,g⟩ := (e _).mp hw
    obtain ⟨l,r⟩ := op_inj (M:=M) g
    exact r.trans (congrArg c (decode_eq ((cls_eq hy).mp l)).symm)
  · intro q hq
    obtain ⟨y,hy,rfl⟩ := (hY _).mp hq
    obtain ⟨x,hx,rfl⟩ := decode_onto hy
    exact ⟨_,graph _ hx⟩

theorem quotient_surjections (M : Model.{u}) :
    ∃ F G : M.obj, OntoGraph M F (Q M) (X1 M) ∧ OntoGraph M G (Q M) (X3 M) ∧
      ∀ x, M.mem x (cantor M) →
        M.atPair F (cls M x) (cls1 M (decode M x)) ∧
        M.atPair G (cls M x) (cls3 M (decode M x)) := by
  obtain ⟨F,hf,f⟩ := project M _ _ (X1_spec M) (cls1V (decodeV (V.root M)))
  obtain ⟨G,hg,g⟩ := project M _ _ (X3_spec M) (cls3V (decodeV (V.root M)))
  exact ⟨F,G,hf,hg,fun _ hx => ⟨f _ hx,g _ hx⟩⟩

end IU641.FO
