import IU4101Dictionary

open IU16410 IU823FO Classical
noncomputable section
namespace IU4101LookupBank
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 11000000
set_option maxRecDepth 8500

/-- A field with first component zero is a constant. A nonzero
    tag denotes N plus its stored offset. -/
def field (N₀ t : N M) := if lo t = 0 then hi t else plus N₀ (hi t)

def index (N₀ t : N M) := tab (lo t) (fun j => field N₀ (look t j))

theorem field_code {N₀ t : Γ → N M} (dn : Num A N₀) (dt : Num A t) :
    Num A (fun p => field (N₀ p) (t p)) :=
  Num.cond (dt.lo.eq (Num.const 0)) dt.hi (dn.add dt.hi)

theorem index_code {N₀ t : Γ → N M} (dn : Num A N₀) (dt : Num A t) :
    Num A (fun p => index (N₀ p) (t p)) :=
  dt.lo.tab (show FnV A (fun p j => field (N₀ p) (look (t p) j)) from
    field_code dn.up (dt.up.look (Num.norm (V.last A))))

private theorem index_inside (N₀ t : N M) : Inside (fun j => field N₀ (look t j)) :=
  graph_exists (field_code (Num.const N₀) ((Num.const t).look (Num.norm (V.root M))))

theorem stack_traces_bound {f : Fn M} (hf : Inside f) {i n : N M} (h : i < n) :
    f i ≤ stack f n := by
  apply D.ind (r:=fun n => i < n → f i ≤ stack f n) _ _ _ n h
  · let n := Num.norm (V.root M)
    let g := FnV.fixed (A:=base M) hf
    have a := Num.const (A:=base M) (f i)
    have b := (n.tab g).hi
    have c : D (base M) (fun x => f i ≤ stack f (asN M x)) := by
      exact ((a.eq b).or (a.lt b)).congr (fun _ => by rw [tab,hi_cp]; exact Iff.rfl)
    exact ((Num.const i).lt n).imp c
  · exact fun p => (lt0 _ p).elim
  · intro n ih step
    rw [stack_s hf]
    rcases ltS.mp step with rfl|le
    · exact cpL _ _
    · exact ll (ih le) (cpR _ _)

def Variable (t : N M) := ∃ j : N M, j < lo t ∧ lo (look t j) ≠ 0

theorem variable_code {t : Γ → N M} (dt : Num A t) :
    D A (fun p => Variable (t p)) := by
  apply D.exN
  let j := Num.norm (V.last A)
  exact (j.lt dt.up.lo).and (((dt.up.look j).lo.eq (Num.const 0)).neg)

theorem index_large {t : N M} (h : Variable t) (N₀ : N M) : N₀ ≤ index N₀ t := by
  obtain ⟨j,jt,jv⟩ := h
  have q := stack_traces_bound (index_inside N₀ t) jt
  change field N₀ (look t j) ≤ stack (fun k => field N₀ (look t k)) (lo t) at q
  unfold index tab
  exact ll (ll (by unfold field; rw [ite_eq_right jv]; exact leP _ _) q) (cpR _ _)

def pattern (w j : N M) := lo (look w j)
def desired (w j : N M) := IU823FO.bool (hi (look w j))
def address (w N₀ j : N M) := index N₀ (pattern w j)

def Separates (w N₀ : N M) :=
  ∀ i j : N M, i < lo w → j < lo w → address w N₀ i = address w N₀ j → i = j

/-- The literal finite prescriptions in the printed lookup-table
    paragraph: every entry contains a variable integer field, and
    different requested records eventually have different codes. -/
def Lawful (w : N M) :=
  (∀ j : N M, j < lo w → Variable (pattern w j)) ∧
  ∃ k : N M, ∀ n : N M, k < n → Separates w n

theorem address_code {w N₀ j : Γ → N M} (dw : Num A w) (dn : Num A N₀) (dj : Num A j) :
    Num A (fun p => address (w p) (N₀ p) (j p)) := index_code dn (dw.look dj).lo

theorem separates_code {w N₀ : Γ → N M} (dw : Num A w) (dn : Num A N₀) :
    D A (fun p => Separates (w p) (N₀ p)) := by
  apply D.allN
  apply D.allN
  let i := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  let d := dw.up.up
  let n := dn.up.up
  exact (i.lt d.lo).imp ((j.lt d.lo).imp
    (((address_code d n i).eq (address_code d n j)).imp (i.eq j)))

theorem lawful_code {w : Γ → N M} (dw : Num A w) : D A (fun p => Lawful (w p)) := by
  apply D.and
  · apply D.allN
    let j := Num.norm (V.last A)
    exact (j.lt dw.up.lo).imp (variable_code (dw.up.look j).lo)
  · apply D.exN
    apply D.allN
    let k := (Num.norm (V.last A)).up
    let n := Num.norm (V.last A.up)
    exact (k.lt n).imp (separates_code dw.up.up n)

def CanPlace (w part b N₀ : N M) :=
  lo N₀ = part ∧ b < N₀ ∧ Separates w N₀

theorem can_place_code {w p b n : Γ → N M} (dw : Num A w) (dp : Num A p)
    (db : Num A b) (dn : Num A n) : D A (fun t => CanPlace (w t) (p t) (b t) (n t)) :=
  (dn.lo.eq dp).and ((db.lt dn).and (separates_code dw dn))

theorem can_place {w : N M} (h : Lawful w) (p b : N M) :
    ∃ n, CanPlace w p b n := by
  obtain ⟨k,d⟩ := h.2
  let n := cp p (S (cp k b))
  have larger : cp k b < n := tll (next _) (cpR _ _)
  exact ⟨n,lo_cp _ _,llt (cpR _ _) larger,d n (llt (cpL _ _) larger)⟩

def place (w p b : N M) :=
  pick 0 (TraceP.Least (CanPlace w p b))

theorem place_code {w p b : Γ → N M} (dw : Num A w) (dp : Num A p) (db : Num A b) :
    Num A (fun t => place (w t) (p t) (b t)) := by
  unfold place TraceP.Least
  apply Num.pick
  let n := Num.norm (V.last A)
  apply D.and (can_place_code dw.up dp.up db.up n)
  apply D.allN
  let i := Num.norm (V.last A.up)
  exact (i.lt n.up).imp (can_place_code dw.up.up dp.up.up db.up.up i).neg

theorem place_spec {w : N M} (h : Lawful w) (p b : N M) : CanPlace w p b (place w p b) := by
  obtain ⟨k,d⟩ := TraceP.least_exists (p:=CanPlace w p b)
    (can_place_code (Num.const w) (Num.const p) (Num.const b) (Num.norm (V.root M))) (can_place h p b)
  have eq : place w p b = k := pick_spec (p:=TraceP.Least (CanPlace w p b)) d
    (fun _ e => anti (TraceP.Least.le e d.1) (TraceP.Least.le d e.1))
  rw [eq]
  exact d.1

def request (n : N M) := hi (hi n)
def requestedPart (n : N M) := lo n
def requestedBound (n : N M) := lo (hi n)

def placement (n s : N M) :=
  place (request n) (requestedPart n) (cp (lo s) (requestedBound n))
def step (n s : N M) :=
  cp (cp (lo s) (stack (address (request n) (placement n s)) (lo (request n)))) (placement n s)

theorem placement_code {n s : Γ → N M} (dn : Num A n) (ds : Num A s) :
    Num A (fun x => placement (n x) (s x)) :=
  place_code dn.hi.hi dn.lo (ds.lo.cp dn.hi.lo)

theorem step_code {n s : Γ → N M} (dn : Num A n) (ds : Num A s) :
    Num A (fun x => step (n x) (s x)) := by
  let v := placement_code dn ds
  let w := dn.hi.hi
  have bank : FnV A (fun x => address (request (n x)) (placement (n x) (s x))) := by
    exact address_code w.up v.up (Num.norm (V.last A))
  have st : Num A (fun x => stack (address (request (n x)) (placement (n x) (s x))) (lo (request (n x)))) := by
    have eq : (fun x => hi (tab (lo (request (n x))) (address (request (n x)) (placement (n x) (s x))))) =
        fun x => stack (address (request (n x)) (placement (n x) (s x))) (lo (request (n x))) := by
      funext x
      simp [tab]
    exact eq ▸ (w.lo.tab bank).hi
  exact (ds.lo.cp st).cp v

def run (n : N M) := iter 0 step n
def cap (n : N M) := lo (run n)
def assigned (n : N M) := hi (run (S n))

theorem run_code {n : Γ → N M} (dn : Num A n) : Num A (fun x => run (n x)) :=
  Num.iter (Num.const 0) dn
    (step_code (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

private theorem advance (n : N M) : run (S n) = step n (run n) :=
  iter_succ 0 (fun h k => step_code h k) n

theorem cap_next (n : N M) : cap n ≤ cap (S n) := by
  unfold cap
  rw [advance,step,lo_cp]
  exact cpL _ _

theorem cap_mono {i n : N M} (h : i ≤ n) : cap i ≤ cap n := by
  apply D.ind (r:=fun n => i ≤ n → cap i ≤ cap n) _ _ _ n h
  · let n := Num.norm (V.root M)
    let g := (run_code n).lo
    exact (((Num.const i).eq n).or ((Num.const i).lt n)).imp
      (((Num.const (cap i)).eq g).or ((Num.const (cap i)).lt g))
  · rintro (rfl|l)
    · exact IU823FO.refl _
    · exact (lt0 _ l).elim
  · intro n ih e
    rcases e with rfl|l
    · exact IU823FO.refl _
    · exact ll (ih (ltS.mp l)) (cap_next n)

theorem assigned_spec {n : N M} (h : Lawful (request n)) :
    CanPlace (request n) (requestedPart n) (cp (cap n) (requestedBound n)) (assigned n) := by
  unfold assigned
  rw [advance,step,hi_cp]
  exact place_spec h _ _

theorem assigned_gt {n i : N M} (h : Lawful (request n)) (k : i < lo (request n)) :
    cap n < address (request n) (assigned n) i := by
  have a := (assigned_spec h).2.1
  have b := index_large (h.1 i k) (assigned n)
  exact tll (llt (cpL _ _) a) b

theorem assigned_bounded {n i : N M} (k : i < lo (request n)) :
    address (request n) (assigned n) i ≤ cap (S n) := by
  have read : assigned n = placement n (run n) := by unfold assigned; rw [advance,step,hi_cp]
  have atAll : Inside (address (request n) (assigned n)) :=
    graph_exists (address_code (Num.const (request n)) (Num.const (assigned n)) (Num.norm (V.root M)))
  have b := stack_traces_bound atAll k
  unfold cap
  rw [advance,step,lo_cp,←read]
  exact ll b (cpR _ _)

def Occurs (r n j : N M) :=
  Lawful (request n) ∧ j < lo (request n) ∧ address (request n) (assigned n) j = r

theorem occurs_code {r n j : Γ → N M} (dr : Num A r) (dn : Num A n) (dj : Num A j) :
    D A (fun x => Occurs (r x) (n x) (j x)) :=
  (lawful_code dn.hi.hi).and ((dj.lt dn.hi.hi.lo).and
    ((address_code dn.hi.hi (run_code dn.s).hi dj).eq dr))

theorem unique_occurrence {r n j m k : N M} (h : Occurs r n j) (q : Occurs r m k) :
    n = m ∧ j = k := by
  have before {n j m k : N M} (s : n < m) (h : Occurs r n j) (q : Occurs r m k) : False := by
    have u := assigned_bounded h.2.1
    have v := assigned_gt q.1 q.2.1
    rw [h.2.2] at u
    rw [q.2.2] at v
    exact ir _ (tll v (ll u (cap_mono (Sle.mpr s))))
  have e : n = m := by
    rcases total n m with (p|p)|p
    · exact p
    · exact (before p h q).elim
    · exact (before p q h).elim
  subst m
  exact ⟨rfl,(assigned_spec h.1).2.2 j k h.2.1 q.2.1 (h.2.2.trans q.2.2.symm)⟩

def Marked (r : N M) :=
  ∃ n j, Occurs r n j ∧ desired (request n) j = 1

theorem marked_code {r : Γ → N M} (dr : Num A r) : D A (fun x => Marked (r x)) := by
  apply D.exN
  apply D.exN
  let n := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  exact (occurs_code dr.up.up n j).and (((n.hi.hi.look j).hi.bool).eq (Num.const 1))

def lookup (r : N M) : N M := if Marked r then 1 else 0

theorem lookup_inside (M : Model.{u}) : Inside (@lookup M) := by
  apply graph_exists
  exact Num.cond (marked_code (Num.norm (V.root M))) (Num.const 1) (Num.const 0)

theorem assigned_correct {r n j : N M} (h : Occurs r n j) :
    lookup r = desired (request n) j := by
  unfold lookup
  by_cases d : desired (request n) j = 1
  · rw [ite_eq_left ⟨n,j,h,d⟩,d]
  · have r' : ¬ Marked r := by
      rintro ⟨m,k,t,z⟩
      obtain ⟨rfl,rfl⟩ := unique_occurrence h t
      exact d z
    rw [ite_eq_right r']
    unfold desired IU823FO.bool at d ⊢
    by_cases e : hi (look (request n) j) = 0
    · rw [ite_eq_left e]
    · exact (d (ite_eq_right e)).elim

/-- The single internal real lookup table from the printed finite
    variable-offset prescription argument. Each requested part is
    the actual infinite fibre of the first pairing coordinate. -/
theorem actual_lookup_table (M : Model.{u}) :
    ∃ r : Real M, ∀ w p b : N M, Lawful w → ∃ N₀ : N M,
      lo N₀ = p ∧ b < N₀ ∧
      ∀ j : N M, j < lo w → bit r (address w N₀ j) = desired w j := by
  let r := tape (@lookup M)
  refine ⟨r,fun w p b law => ?_⟩
  let n := cp p (cp b w)
  have req : request n = w := by simp [request,n]
  have part : requestedPart n = p := by simp [requestedPart,n]
  have bound : requestedBound n = b := by simp [requestedBound,n]
  have good := assigned_spec (req.symm ▸ law)
  refine ⟨assigned n,good.1.trans part,?_ ,fun j h => ?_⟩
  · exact llt (bound ▸ cpR (cap n) (requestedBound n)) good.2.1
  · have record : Occurs (address w (assigned n) j) n j := by
      unfold Occurs
      rw [req]
      exact ⟨law,h,rfl⟩
    change bit (tape (@lookup M)) (address w (assigned n) j) = desired w j
    rw [(lookup_inside M).bit_tape]
    have e := assigned_correct record
    rw [e,req]
    unfold desired IU823FO.bool
    split <;> simp [nz]

end IU4101LookupBank
