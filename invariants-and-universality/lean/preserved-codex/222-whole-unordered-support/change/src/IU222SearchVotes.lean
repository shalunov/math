import IU222DurableVote
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


open IU225.PackedProgram IU225.FiniteCert
set_option maxHeartbeats 16000000
variable {o : Fn M} {G : M.obj} {U : N M → Real M → N M} {r s : Real M}
    {B a z y c i j l b v : N M}

variable {x W E C : Real M} {h n d k : N M}

theorem fits_test (u : Computes o (bit (rep G r i))) (U : N M → Real M → N M)
    {z : Fn M} (g : Computes o z) : Tests o (fun t => Fits G U r i (z t)) := by
  unfold Fits Agree
  apply Tests.and (Tests.eq g.left (Computes.kon _))
  apply Tests.allBelow _ g.right.left
  exact Tests.eq (word_program (g.right.ap Computes.ident.left) Computes.ident.right)
    (u.ap Computes.ident.right)

def VoteEvidence (G : M.obj) (U : N M → Real M → N M) (B l : N M)
    (r s : Real M) (i j t : N M) :=
  let z := lo (hi (hi t))
  let c := hi (hi (hi t))
  FitsPair G U r s i j z ∧ z < c ∧ look (votesAt B l c (lo (hi t)) (lo t)) z = 0

theorem vote_evidence_test (g : Computes o (bit (rep G r i))) (u : Computes o (bit (rep G s j)))
    (U : N M → Real M → N M) (B l : N M) :
    Tests o (VoteEvidence G U B l r s i j) := by
  let a := Computes.ident (o:=o)
  let z := a.right.right.left
  let c := a.right.right.right
  exact ((fits_test g U z.left).and (fits_test u U z.right)).and ((Tests.lt z c).and
    (Tests.zero ((votes_comp B l c a.right.left a.left).look z)))

theorem search_votes (e : degree (rep G r i) = degree (rep G s j))
    (v : ∀ d a, Accepts G U B l r s i j d a ↔ a = bit x d) :
    TLe x (rep G r i) := by
  let R := rep G r i
  let E := VoteEvidence G U B l r s i j
  have u : Tests (bit R) E := vote_evidence_test (TLe.refl _) ((degree_eq _ _).mp e).2 U B l
  let q := fun d => minim (fun m => E (cp d m))
  have h (d : N M) : Smallest (fun m => E (cp d m)) (q d) := by
    obtain ⟨z,f,c,w,t⟩ := (v d _).mpr rfl
    refine min_spec (P:=fun m => E (cp d m))
      (fun a => tests_definable u ((Num.const d).cp a)) ⟨cp (bit x d) (cp z c),?_⟩
    simp only [E,VoteEvidence,lo_cp,hi_cp]
    exact ⟨f,w,t⟩
  have g : Computes (bit R) q := Computes.search u (by
    intro d
    exact ⟨ite_eq_left (h d).1,fun m y => by rw [ite_eq_right ((h d).2 m y)]; exact nz⟩)
  apply g.left.cong
  intro d
  apply (v d _).mp
  have t := (h d).1
  simp only [E,VoteEvidence,lo_cp,hi_cp] at t
  exact ⟨_,t.1,_,t.2⟩

theorem no_survivor (z : Regular G x E n r) (o : Obstruction x n G C E)
    (v : ∀ d, ValidAt x W E k l G n B U d)
    (y : Survives x W k l 0 r) : False := by
  obtain ⟨a,_,m⟩ := payload_edge z
  let s := addBits r (payload x)
  let j := mate G n r s 0
  have g : Aligned x E G n r s 0 j := initial_pair o a o.positive
  have t : TLe x (rep G r 0) := by
    apply search_votes (U:=U) (B:=B) (l:=l) g.2.2.2.2.2
    intro d b
    have e := v d 0 r 0 j b y
    rw [mask_zero,zp] at e
    exact e g
  have h : TLe x (pairOracle G n r s 0 0 0) :=
    t.trans ((join_l _ _).trans (join_l _ _))
  obtain ⟨c,e⟩ := (tLe_iff_certificates _ _).mp h
  exact m _ o.positive 0 0 c e

/-- A durable tree forces a forbidden computation. Consequently the
revealed case entails a finite numerical failure of expansion. -/
theorem eventual_pressure (ad : AD M) (o : Obstruction x n G C E) (v : Eventual G n)
    (l : N M) : FinitePressure (three M) l := by
  obtain ⟨T,D₀,t,u,h⟩ := v
  obtain ⟨B,W,w,g⟩ := fixed_table ad o t u h (twice l) (S (three M))
  have y := durable_vote o t u (fun h => (g h).2)
  apply finite_pressure (x:=x) (W:=W)
  apply byContradiction
  intro a
  have m := durable_positive (P:=Regular G x E n) ad (regularD _ _ _ _)
    (regular_ae ad o) w a
  exact m (vacuous_null fun _ p => no_survivor p.1 o y p.2)

end IU222FO.Decode
