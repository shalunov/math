import IU222InvariantEvent

open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4800

open IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
open IU225.PackedProgram IU225.FiniteCert

variable {a b : Fn M}

theorem read_ticket (r : Real M) (h : Computes (bit r) a) (v : Computes (bit r) b) :
    Computes (bit r) (fun j => bit (join r (tag (a j))) (b j)) := by
  have d := (compDiv (bit r)).ap v
  apply (d.right.ifz ((TLe.refl r).ap d.left)
    (d.left.iflt h (Computes.kon 1) (Computes.kon 0))).cong
  intro j
  rcases parity (b j) with ⟨i,e|e⟩
  · simp only [e,div_even,hi_cp,lo_cp,ite_true]
    exact (join_spec _ _ i).1.symm
  simp only [e,div_odd,hi_cp,lo_cp,ite_eq_right nz]
  exact (tag_bit _ _).symm.trans (join_spec _ _ i).2.symm

theorem compute_lookup (r : Real M) (h : Computes (bit r) a) (v : Computes (bit r) b) :
    Computes (bit r) (fun j => Lookup (b j) (join r (tag (a j)))) := by
  apply v.right.look
  apply Computes.tab (r:=fun j => bit (join r (tag (a j)))) v.left
  exact read_ticket r (h.ap Computes.ident.left) Computes.ident.right

/-- Query carries the entire finite table, parent label, generator and
parent ticket as numbers. The only oracle is the parent representative. -/
def dispatch (r : Real M) (q : N M) :=
  Lookup (look (lo q) (lo (hi q))) (join r (tag (hi (hi q))))

def command (B i a t : N M) := cp B (cp (cp i a) t)

theorem dispatch_program (r : Real M) :
    Computes (bit r) (dispatch r) :=
  compute_lookup r Computes.ident.right.right
    (Computes.ident.left.look Computes.ident.right.left)

/-- The four fields of a query are command, bit address, proposed
answer and finite verification table. It is decidable even at a
spurious edge, where search for a *successful* table may diverge. -/
def Query (r : Real M) (z : N M) :=
  Checks (bit r) (hi (dispatch r (lo z))) (lo (hi z)) (lo (hi (hi z))) (hi (hi (hi z)))

theorem test_queries (r : Real M) : Tests (bit r) (Query r) :=
  tests_checks (bitIn r) ((dispatch_program r).ap Computes.ident.left).right
    Computes.ident.right.left Computes.ident.right.right.left
    Computes.ident.right.right.right

theorem query_program (r : Real M) :
    ∃ c, Evaluates (bit r) c (fun z => if Query r z then 0 else 1) :=
  (program_iff (bitIn r)).mp (test_queries r)

variable {x C E r : Real M} {n i m a B : N M} {G : M.obj}
    {F : N M → Real M → Real M} {T : N M → Real M → N M} {P : Real M → Prop}

/-- Exactness is simultaneous for all internal addresses. In particular
the same search can never accept a competing answer. -/
theorem dispatch_exact (o : Obstruction x n G C E)
    (h : ¬ TableMiss x E G n m F (received G T) T P B r)
    (l : i < n) (u : a < m) (p : P r) (e : Edge x E r (F a r)) :
    let j := mate G n r (F a r) i
    let q := command B i a (T i r)
    let c := dispatch (rep G r i) q
    lo (lo c) = j ∧ hi (lo c) = T j (F a r) ∧
    ∀ k v, (∃ w, Query (rep G r i) (cp q (cp k (cp v w)))) ↔
      v = bit (rep G (F a r) j) k := by
  dsimp only
  have t := readout_of_table o h l u p e
  dsimp only at t
  simp only [Query,dispatch,command,lo_cp,hi_cp]
  refine ⟨t.1,t.2.1,fun k v => ?_⟩
  obtain ⟨w,d⟩ := t.2.2 k
  exact ⟨fun ⟨_,y⟩ => checks_unique y d,fun eq => eq.symm ▸ ⟨w,d⟩⟩

/-- Each successful query has a finite prefix of the parent record
that still accepts this particular witness. Both the command length
and oracle use are covered in the bound. -/
theorem query_local {s : Real M} {q k v w : N M}
    (h : Query r (cp q (cp k (cp v w))))
    (d : Agree r s (plus (lo (look (lo q) (lo (hi q)))) (lo w))) :
    Query s (cp q (cp k (cp v w))) := by
  let L := lo (look (lo q) (lo (hi q)))
  have j : Agree (join r (tag (hi (hi q)))) (join s (tag (hi (hi q)))) L := by
    intro z l
    rcases parity z with ⟨i,rfl|rfl⟩
    · unfold ev at *
      rw [(join_spec _ _ _).1,(join_spec _ _ _).1]
      exact d i (tll (llt (leP _ _) l) (leP _ _))
    unfold ev
    rw [(join_spec _ _ _).2,(join_spec _ _ _).2]
  have eq : dispatch r q = dispatch s q := congrArg (look _) (cyl_eq j)
  simp only [Query,lo_cp,hi_cp] at h ⊢
  rw [← eq]
  exact checks_prefix (fun i l => d i (tll l (leQ _ _))) h

end IU222FO.Decode
