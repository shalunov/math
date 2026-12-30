import FirstJump.Internal.Shifted.Random
import RR.ModelRoundDigits
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open RR.Internal.Chart RR.Internal.Consumer Computes
variable {B b X Y r s t a c m : Real M} {n v k₀ : N M}


/-- We use the monograph's dyadic affine comparison chart. Leave the
comparison bit free at all ties when forming the closed name class. -/
def Valid (B r a : Real M) :=
  ∀ i n, (Sees B i 0 r n → bit a i = 0) ∧ (Sees B i 1 r n → bit a i = 1)
def Names (B c : Real M) := ∃ r a, c = join r a ∧ Valid B r a
def Regular (B r : Real M) :=
  ∀ k, (∃ n, Sees B k 0 r n) ∨ ∃ n, Sees B k 1 r n
def canonical (B r : Real M) := join r (answer B r)
def present (b B r : Real M) := join b (canonical B r)

theorem validD (B : Real M) (p : RV A x) (q : RV A y) :
    D A (fun z => Valid B (x z) (y z)) := by
  apply D.allN
  apply D.allN
  let i := (Num.norm (V.last A)).up
  let n := Num.norm (V.last A.up)
  exact ((seesD B i 0 p.up.up n).imp ((bitD q.up.up i).eq (Num.const _))).and
    ((seesD B i 1 p.up.up n).imp ((bitD q.up.up i).eq (Num.const _)))

theorem namesD (B : Real M) : Region M (Names B) := by
  intro Γ A z t
  apply D.exR
  apply D.exR
  let r := (RV.view (V.last A)).up
  let a := RV.view (V.last A.up)
  exact (Representation.eqD t.up.up (r.join a)).and (validD B r a)

theorem regularD (B : Real M) : Region M (Regular B) := by
  intro Γ A z t
  apply D.allN
  let i := (Num.norm (V.last A)).up
  let n := Num.norm (V.last A.up)
  exact (D.exN (seesD B i 0 t.up.up n)).or (D.exN (seesD B i 1 t.up.up n))

theorem presentD (b B : Real M) (p : RV A x) :
    RV A (fun z => present b B (x z)) := by
  apply (RV.const b).join
  apply p.join
  apply FnV.tape
  apply Num.cond _ (Num.const _) (Num.const _)
  apply D.exN
  exact seesD B (Num.norm (V.last A)).up 1 p.up.up (Num.norm (V.last A.up))

theorem canonical_valid (h : Coordinates B) (r : Real M) : Valid B r (answer B r) := by
  intro i n
  constructor
  · intro u
    have v : bit (answer B r) i = 0 ∨ bit (answer B r) i = 1 := by unfold bit;split <;> simp
    exact v.resolve_right fun w => ((answer_yes _ _ _).mp w).elim fun _ t => exclusive h t u
  exact fun t => (answer_yes ..).mpr ⟨_,t⟩

theorem canonical_name (h : Coordinates B) (r : Real M) : Names B (canonical B r) :=
  ⟨r,_,rfl,canonical_valid h r⟩

theorem regular_ae (h : Coordinates B) : AE (Regular B) := by
  obtain ⟨L,t,l⟩ := avoid_ties h
  exact (random_ae L).mono (fun r a => l r (small_avoid t (TLe.refl _) a))

/-- An arbitrary tie choice never creates a false *strict* cut.
We test a shifted query with a positive margin before enumerating a bit. -/
def offset (i n : N M) := compareAt i 1 1 n

theorem opposite (i n k : N M) :
    compareAt (offset i n) 0 0 k = compareAt (compareAt i 0 1 n) 1 0 k := by
  unfold offset compareAt
  simp only [lo_cp,hi_cp,ite_eq_right nz,ite_true,p0]

theorem valid_read (h : Coordinates B) (a₀ : Valid B r a) (i : N M) :
    bit B i = 1 ↔ ∃ w, bit a (cp (offset i (lo w)) (hi w)) = 1 := by
  constructor
  · intro t
    obtain ⟨n,l⟩ := h.margin i t
    obtain ⟨j,u,v⟩ := (reveal h r (offset i n)).mp l
    exact ⟨cp n j,by rw [lo_cp,hi_cp];exact (a₀ _ _).2 v⟩
  rintro ⟨w,g⟩
  rcases h.locate i 0 1 (lo w) (next _) with t|t
  · exact (h.origin _ _).mp t
  have e : Sees B (cp (offset i (lo w)) (hi w)) 0 r 0 := by
    apply sees_no.mpr
    rw [lo_cp,hi_cp,ev0,p0,path,iter_zero _ (advanceDef _),BoundAt,opposite]
    exact (h.origin _ _).mpr t
  exact (nz (g.symm.trans ((a₀ _ _).1 e))).elim

theorem name_scans (h : Coordinates B) (v : Names B c) (l : TLe c X) : Scans X B := by
  obtain ⟨r,a,rfl,t⟩ := v
  have u := (join_r _ _).trans l
  have q : Computes (bit X) (fun z => offset (lo z) (lo (hi z))) :=
    Computes.trans (null_le X) (comparePC ident.left (kon 1) (kon 1) ident.right.left)
  exact ⟨fun i w => bit a (cp (offset i (lo w)) (hi w)) = 1,
    Check.eq (Computes.ap u (q.pair ident.right.right)) (kon 1),valid_read h t⟩

theorem reads_canonical (p : Coordinates B) (h : Regular B r)
    (u : Scans X B) (v : TLe r X) : TLe (canonical B r) X := by
  apply scans_graph.mp
  exact (u.join_right (graph_le v)).through ⟨reader M,forward p h⟩

theorem reads_shift (p : Coordinates B) (h : Regular B r) (v : Names B c) :
    TLe (present b B r) (join (join b c) r) :=
  join_le ((join_l _ _).trans (join_l _ _)) (reads_canonical p h
    (name_scans p v ((join_r _ _).trans (join_l _ _))) (join_r _ _))

theorem joined_presentations (p : Coordinates B) (u : Regular B r) (v : Regular B s)
    (b : Real M) : degree (join (present b B r) s) = degree (join (present b B s) r) := by
  apply (degree_eq _ _).mpr
  exact ⟨join_le (reads_shift p u (canonical_name p s))
    ((join_l _ _).trans ((join_r _ _).trans (join_l _ _))),
    join_le (reads_shift p v (canonical_name p r))
    ((join_l _ _).trans ((join_r _ _).trans (join_l _ _)))⟩

end FirstJump.Internal.Shifted
