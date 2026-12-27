import IU222MatchedCodes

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

def Signals (M : Model.{u}) (Y : N M → Real M → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {r : Γ → Real M},
    Num A i → RV A r → RV A (fun t => Y (i t) (r t))

def Indices (M : Model.{u}) (J : N M → Real M → N M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {r : Γ → Real M},
    Num A i → RV A r → Num A (fun t => J (i t) (r t))

theorem table_bank (ad : AD M) {P : N M → Real M → Prop}
    {Y : N M → Real M → Real M} {J : N M → Real M → N M}
    (p : ChoiceDef M P) (f : Signals M Y) (g : Indices M J)
    (dep : ∀ i r s, P i r → P i s → Y i r = Y i s → J i r = J i s) (b k : N M) :
    ∃ T : N M, Thin (fun r => ∃ i, i < b ∧ P i r ∧
      ¬ Lookup (look T i) (Y i r) = J i r) k := by
  let bad := fun i t r => P i r ∧ ¬ Lookup t (Y i r) = J i r
  let Q := fun i t => Thin (bad i t) (plus k (S i))
  have d : SeqDef M Q := by
    intro Γ A i t a c
    let r := RV.view (V.last A.up)
    exact thinD ((Num.const _).add a.s)
      ((p a.up.up r).and ((lookupD c.up.up (f a.up.up r)).eq (g a.up.up r)).neg)
  have ex (i) : ∃ t, Q i t :=
    prefix_table ad (P:=P i) (Y:=Y i) (J:=J i)
      (fun r => p (Num.const _) r) (fun r => f (Num.const _) r)
      (fun r => g (Num.const _) r) (dep i) _
  let t := fun i => minim (Q i)
  have h : Inside t := graph_exists (minD (P:=fun a => Q (asN M a))
    (d (Num.norm (V.root M)).up (Num.norm (V.last _))))
  have fd : ChoiceDef M (fun i => bad i (t i)) := fun i r =>
    (p i r).and ((lookupD ((FnV.fixed h).call i) (f i r)).eq (g i r)).neg
  have v := thin_sum (k:=k) ad fd (fun i => (min_spec (d.row _) (ex i)).1)
  refine ⟨tab b t,v.sub ?_⟩
  rintro r ⟨i,l,u,e⟩
  rw [look_tab h l] at e
  exact ⟨i,u,e⟩

theorem tagD {i : Γ → N M} (a : Num A i) :
    RV A (fun t => tag (i t)) := by
  apply FnV.tape
  exact Num.cond ((Num.norm (V.last A)).lt a.up) (Num.const 1) (Num.const 0)

theorem edgeD (x E : Real M) {r s : Γ → Real M} (a : RV A r) (b : RV A s) :
    D A (fun t => Edge x E (r t) (s t)) :=
  (allOpenD (RV.const _) a).neg.and ((allOpenD (RV.const _) b).neg.and
    ((V.degree ((RV.const _).join a)).eq (V.degree ((RV.const _).join b))))

variable {G : M.obj} {x C E : Real M} {n : N M}
variable {F : N M → Real M → Real M} {T : N M → Real M → N M}

def send (G : M.obj) (n : N M) (T : N M → Real M → N M)
    (r s : Real M) (i : N M) :=
  instruction G n r s i (T (mate G n r s i) s)

def TableMiss (x E : Real M) (G : M.obj) (n d : N M)
    (F Y : N M → Real M → Real M) (T : N M → Real M → N M)
    (P : Real M → Prop) (B : N M) (r : Real M) :=
  ∃ i a, i < n ∧ a < d ∧ P r ∧ Edge x E r (F a r) ∧
    ¬ Lookup (look B (cp i a)) (Y i r) = send G n T r (F a r) i

theorem edge_tables (ad : AD M) (x E : Real M) (G : M.obj) (n : N M)
    {P : Real M → Prop} (p : Region M P) (f : Signals M F) (t : Indices M T)
    {Y : N M → Real M → Real M} (y : Signals M Y)
    (inj : ∀ i, i < n → ∀ r s, P r → P s → Y i r = Y i s → r = s)
    (d k : N M) : ∃ B, Thin (TableMiss x E G n d F Y T P B) k := by
  let D := fun j r => lo j < n ∧ hi j < d ∧ P r ∧ Edge x E r (F (hi j) r)
  let L := fun j r => send G n T r (F (hi j) r) (lo j)
  have v : ChoiceDef M D := fun j r => (j.lo.lt (Num.const _)).and
    ((j.hi.lt (Num.const _)).and ((p r).and (edgeD _ _ r (f j.hi r))))
  have q : Indices M L := by
    intro Γ A j r b a
    let z := f b.hi a
    exact instructionD G n a z b.lo (t (mateD G n a z b.lo) z)
  obtain ⟨B,h⟩ := table_bank ad (Y:=fun j => Y (lo j)) v
    (fun j r => y j.lo r) q (fun _ _ _ a b e =>
      congrArg _ (inj _ a.1 _ _ a.2.2.1 b.2.2.1 e)) (cp n d) k
  refine ⟨B,h.sub ?_⟩
  rintro r ⟨i,a,l,u,p',e,j⟩
  refine ⟨cp i a,cp_lt (llt (monoL _ (.inr l)) (strictR n u)),?_⟩
  simpa only [D,L,lo_cp,hi_cp] using And.intro (And.intro l
    (And.intro u (And.intro p' e))) j

def received (G : M.obj) (T : N M → Real M → N M) (i : N M) (r : Real M) :=
  record (value G r) i (T i r)

theorem receivedD (G : M.obj) (t : Indices M T) : Signals M (received G T) :=
  fun i r => (repD G r i).join (tagD (t i r))

/-- Actual countable inverse tags suffice. There is one finite bank
for the entire finite system of maps and every parent label. -/
theorem tagged_tables (ad : AD M) (x E : Real M) (G : M.obj) (n : N M)
    {P : Real M → Prop} (p : Region M P) (f : Signals M F) (t : Indices M T)
    (inj : ∀ i, i < n → ∀ r s, P r → P s →
      received G T i r = received G T i s → r = s)
    (d k : N M) : ∃ B, Thin (TableMiss x E G n d F (received G T) T P B) k :=
  edge_tables ad x E G n p f t (receivedD G t) inj d k

/-- Without an inverse hypothesis one can select the instructions on
the input side. This does not make them functions of the received
record. -/
theorem input_tables (ad : AD M) (x E : Real M) (G : M.obj) (n : N M)
    (f : Signals M F) (t : Indices M T) (d k : N M) :
    ∃ B, Thin (TableMiss x E G n d F (fun _ r => r) T (fun _ => True) B) k :=
  edge_tables ad x E G n
    (fun r => ((r.v.eq r.v).congr fun _ => iff_of_true rfl trivial))
    f t (fun _ r => r) (fun _ _ _ _ _ _ e => e) d k

theorem readout_of_table (o : Obstruction x n G C E) {Y : N M → Real M → Real M}
    {P : Real M → Prop} {r : Real M} {i a d B : N M}
    (h : ¬TableMiss x E G n d F Y T P B r) (l : i < n) (u : a < d) (p : P r)
    (e : Edge x E r (F a r)) :
    let j := mate G n r (F a r) i
    let c := Lookup (look B (cp i a)) (Y i r)
    lo (lo c) = j ∧ hi (lo c) = T j (F a r) ∧
    Recognizes (rep G r i) (rep G (F a r) j) (hi c) := by
  have eq : Lookup (look B (cp i a)) (Y i r) = send G n T r (F a r) i :=
    not_not.mp (fun v => h ⟨i,a,l,u,p,e,v⟩)
  dsimp only
  rw [eq]
  exact single_readout o e l _

end IU222FO.Decode
