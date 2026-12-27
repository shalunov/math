import IU8101Boxes

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

/-- Coordinates and the original coded metric data. -/
structure ProductSpace (M : Model.{u}) where
  X : M.obj
  Dm : M.obj
  C : M.obj
  I : M.obj

namespace ProductSpace
variable (B : ProductSpace M)
def Valid := M.sub B.I M.omega ∧ ∃ R, Codes M B.X B.Dm B.C R
def Y := Part M B.X B.I
def chart := piChart M B.X B.Dm B.I
def Near (n : N M) (x y : M.obj) :=
  ∀ i : N M, M.mem i.v B.I → i < n →
    Close M (read M B.Dm i.v) n (read M x i.v) (read M y i.v)
def center (b : N M) := tab M B.I fun j =>
  read M (read M B.C j) (look (hi b) (asN M j)).v
def Ball (b : N M) (x : M.obj) := B.Near (S (lo b)) (B.center b) x
def Ref (b a : N M) := ∀ x, M.mem x B.Y → B.Ball b x → B.Ball a x
def Open (P : M.obj → Prop) :=
  ∀ x, M.mem x B.Y → P x → ∃ n : N M, ∀ y, M.mem y B.Y → B.Near n x y → P y

theorem centerV {b : Γ → N M} (n : Num A b) : V A (fun a => B.center (b a)) := by
  unfold center tab
  apply V.pick (V.const _)
  repeat' first | with_reducible apply Num.look | fo2

theorem nearD {n : Γ → N M} {x y : Γ → M.obj} (j : Num A n) (v : V A x) (w : V A y) :
    D A (fun a => B.Near (n a) (x a) (y a)) := by
  unfold Near Close Sets.atPair
  fd
theorem ballD {n : Γ → N M} {x : Γ → M.obj} (j : Num A n) (v : V A x) :
    D A (fun a => B.Ball (n a) (x a)) := B.nearD j.lo.s (B.centerV j) v
theorem refD {b a : Γ → N M} (u : Num A b) (v : Num A a) :
    D A (fun t => B.Ref (b t) (a t)) := by
  unfold Ref
  repeat' first | with_reducible apply ballD | fo2

theorem center_spec (b : N M) : On M B.I (B.center b) ∧ ∀ i : N M, M.mem i.v B.I →
    read M (B.center b) i.v = read M (read M B.C i.v) (look (hi b) i).v := by
  have a := tab_spec B.I (((V.const B.C).rd (V.root M)).rd
    ((Num.const (hi b)).look (Num.norm (V.root M))).v)
  refine ⟨a.1,fun i h => ?_⟩
  unfold center
  rw [a.2 i.v h,asN_v]

variable {B} {x y z : M.obj} {b a n m : N M}

theorem coord (hx : M.mem x B.Y) {i : N M} (u : M.mem i.v B.I) :
    M.mem (read M x i.v) (read M B.X i.v) := ((mem_part _ _ _ _).mp hx).2 _ u

theorem Valid.point (p : B.Valid) (b : N M) : M.mem (B.center b) B.Y := by
  obtain ⟨R,h⟩ := p.2
  refine (mem_part _ _ _ _).mpr ⟨(B.center_spec b).1,fun j hj => ?_⟩
  let i : N M := ⟨j,p.1 _ hj⟩
  change M.mem (read M (B.center b) i.v) (read M B.X i.v)
  rw [(B.center_spec b).2 i hj]
  exact (h.atCoord i).dense.2.1 _

theorem Valid.diag (p : B.Valid) (hx : M.mem x B.Y) (n : N M) : B.Near n x x := by
  obtain ⟨_,h⟩ := p.2
  intro i hi _
  have d := (h.atCoord i).dist
  exact (d.balls _ _ _ (coord hx hi) (coord hx hi)).mpr (d.diag _ _ (coord hx hi))

theorem Valid.basic (p : B.Valid) (b : N M) : B.Ball b (B.center b) := p.diag (p.point b) _

theorem Valid.mono (p : B.Valid) (hx : M.mem x B.Y) (hy : M.mem y B.Y)
    (h : n ≤ m) (e : B.Near m x y) : B.Near n x y := by
  obtain ⟨_,q⟩ := p.2
  exact fun i hi l => (q.atCoord i).dist.antitone (coord hx hi) (coord hy hi) h (e i hi (tll l h))

theorem Valid.flip (p : B.Valid) (hx : M.mem x B.Y) (hy : M.mem y B.Y)
    (e : B.Near n x y) : B.Near n y x := by
  obtain ⟨_,q⟩ := p.2
  exact fun i hi l => (q.atCoord i).dist.flip (coord hx hi) (coord hy hi) (e i hi l)

theorem Valid.chain (p : B.Valid) (hx : M.mem x B.Y) (hy : M.mem y B.Y) (hz : M.mem z B.Y)
    (u : B.Near (S n) x z) (v : B.Near (S n) y z) : B.Near n x y := by
  obtain ⟨_,q⟩ := p.2
  exact fun i hi l => (q.atCoord i).dense.2.2.2.2 _ _ _ _ (coord hx hi)
    (coord hy hi) (coord hz hi) (u i hi (ltS.mpr (.inr l))) (v i hi (ltS.mpr (.inr l)))

theorem Valid.shrink (p : B.Valid) (hx : M.mem x B.Y) (n : N M) :
    ∃ b : N M, lo b = S n ∧ B.Ball b x ∧ ∀ y, M.mem y B.Y →
      B.Near (lo b) (B.center b) y → B.Near n x y := by
  obtain ⟨_,q⟩ := p.2
  let k := S (S n)
  let f := fun i : N M => index M
    (code M (read M B.Dm i.v) (read M B.C i.v) (read M x i.v)) k
  have t : Inside f := by
    apply graph_exists
    let j := (Num.norm (V.root M)).v
    exact indexN (codeV ((V.const _).rd j) ((V.const _).rd j) ((V.const _).rd j)) (Num.const k)
  let b := cp (S n) (IU823FO.tab k f)
  have e : lo b = S n := lo_cp _ _
  have w : B.Near k x (B.center b) := by
    intro i hi l
    rw [(B.center_spec b).2 i hi,show IU823FO.hi b = IU823FO.tab k f from hi_cp _ _,look_tab t l]
    exact (code_bit _ _ _ _ _ _).mp (chosen_at (hit_code (q.atCoord i) (coord hx hi)) k).1
  refine ⟨b,e,?_,fun y hy u => ?_⟩
  · unfold Ball
    rw [e]
    exact p.flip hx (p.point b) w
  rw [e] at u
  exact p.chain hx hy (p.point b) (p.mono hx (p.point b) (.inr (next _)) w)
    (p.flip (p.point b) hy u)

end ProductSpace
end IU8101.FO
