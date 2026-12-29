import RR.ModelPull

/-! Extract the actual tape from positive column indices. Column zero
is reserved for rounding. At position n use column n+1, independently
of the lengths of all other model-finite prefixes. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Consumer
universe u
variable {M : Model.{u}}
open Classical Computes Listing
set_option maxHeartbeats 2900000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} {i : Γ → N M}
variable {X Y R r s : Real M} {g : Real M → Real M} {a b : Fn M} {p : Op M}

def data (R x : Real M) := join R (Listing.graph x)

theorem graphD (v : RV A x) : RV A (fun z => Listing.graph (x z)) := by
  apply FnV.tape
  let t := Num.norm (V.last A)
  exact Num.cond ((bitD v.up t.lo).eq t.hi) (Num.const _) (Num.const _)

theorem dataD (R : Real M) (v : RV A x) : RV A (fun z => data R (x z)) :=
  (RV.const _).join (graphD v)

def indexAt (p : Op M) (R r : Real M) (n : N M) :=
  minim (fun k => Hits p (data R r) (cp n k))

def Single (p : Op M) (R r : Real M) :=
  ∀ n, ∃ k, Hits p (data R r) (cp n k) ∧ ∀ j, Hits p (data R r) (cp n j) → j = k

theorem indexD (p : Op M) (R : Real M) (v : RV A x) (u : Num A i) :
    Num A (fun z => indexAt p R (x z) (i z)) :=
  minD (P:=fun z k => Hits p (data R (x z)) (cp (i z) k))
    (hitsD p (dataD R v.up) (u.up.cp (Num.norm (V.last A))))

theorem index_spec (h : Single p R r) (n j : N M) :
    Hits p (data R r) (cp n j) ↔ indexAt p R r n = j := by
  obtain ⟨k,a,b⟩ := h n
  have t : Hits p (data R r) (cp n (indexAt p R r n)) :=
    (min_spec (P:=fun i => Hits p (data R r) (cp n i))
      (fun i => hitsD p (RV.const _) ((Num.const _).cp i)) ⟨_,a⟩).1
  exact ⟨fun d => (b _ t).trans (b _ d).symm,fun e => e ▸ t⟩

def selected (p : Op M) (R r : Real M) :=
  tape (fun n => bit r (cp (S n) (indexAt p R r n)))

theorem selectedD (p : Op M) (R : Real M) (v : RV A x) :
    RV A (fun z => selected p R (x z)) := by
  apply FnV.tape
  let n := Num.norm (V.last A)
  exact bitD v.up (n.s.cp (indexD p R v.up n))

theorem selected_field (p : Op M) (R : Real M) :
    Field (fun x => (selected p R x).v) := by
  obtain ⟨G,w⟩ := replace (M.power M.omega)
    ((V.root M).ord (selectedD p R (RV.view (V.root M))).v)
  refine ⟨G,fun z => (w _).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,m,rfl⟩
    let r : Real M := ⟨a,(M.power_spec _ _).mp m⟩
    exact ⟨r,by change M.ordered r.v (selected p R (view M r.v)).v = _; rw [view_eq]⟩
  rintro ⟨X,rfl⟩
  exact ⟨X.v,(M.power_spec _ _).mpr X.sub,by rw [view_eq]⟩

theorem selected_bit (p : Op M) (R r : Real M) (n : N M) :
    bit (selected p R r) n = bit r (cp (S n) (indexAt p R r n)) := by
  let t := Num.norm (V.root M)
  have d : Inside (fun j => bit r (cp (S j) (indexAt p R r j))) :=
    graph_exists (bitD (RV.const r) (t.s.cp (indexD p R (RV.const r) t)))
  rw [selected,d.bit_tape,bit_bool]

def extra (s k : N M) := tab (S (lo s)) (fun j => if j < lo s then look s j else k)

theorem extraPC (u : Computes (Null M) a) (t : Computes (Null M) b) :
    Computes (Null M) (fun i => extra (a i) (b i)) :=
  Computes.tab (r:=fun i j => if j < lo (a i) then look (a i) j else b i)
    u.left.succ (ident.right.iflt (u.ap ident.left).left
      ((u.ap ident.left).look ident.right) (t.ap ident.left))

theorem extra_spec (s k : N M) (X : Real M) :
    Shows (extra s k) X ↔ Shows s X ∧ bit X k = 1 := by
  have g : Inside (fun j => if j < lo s then look s j else k) := graph_exists (by fw)
  unfold extra Shows
  rw [lo_tab]
  constructor
  · intro h
    refine ⟨fun i l => ?_,?_⟩
    · have q := trans l (next _)
      simpa only [look_tab g q,ite_eq_left l] using h i q
    simpa only [look_tab g (next _),ite_eq_right (ir _)] using h _ (next _)
  rintro ⟨h,b⟩ i l
  rw [look_tab g l]
  rcases ltS.mp l with rfl|a
  · rwa [ite_eq_right (ir _)]
  rw [ite_eq_left a]
  exact h _ a

/-- An operator independent of the source, the recovered record, and the
output. A rule for bit n appends precisely one positive graph request. -/
def readColumn (p : Op M) : Op M where
  live z := p.live (cp (cp (lo (lo z)) (lo (hi z))) (hi (hi z)))
  need z := extra (p.need (cp (cp (lo (lo z)) (lo (hi z))) (hi (hi z))))
    (S (ev (cp (cp (S (lo (lo z))) (lo (hi z))) (hi (lo z)))))
  test := p.test.pre ((ident.left.left.pair ident.right.left).pair ident.right.right)
  asks := by
    have c := (ident (o:=Null M) |>.left.left.succ.pair ident.right.left).pair ident.left.right
    exact extraPC (p.asks.ap ((ident.left.left.pair ident.right.left).pair ident.right.right))
      (c.add c).succ

theorem column_rule (p : Op M) (R r : Real M) (z t : N M) :
    Fires (readColumn p) (data R r) z t ↔
      Fires p (data R r) (cp (lo z) (lo t)) (hi t) ∧
      bit r (cp (S (lo z)) (lo t)) = hi z := by
  simp only [Fires,readColumn,lo_cp,hi_cp,extra_spec]
  simp only [data,ev,(join_spec R (Listing.graph r) _).2,graph_spec,lo_cp,hi_cp,and_assoc]

theorem selected_graph (h : Single p R r) :
    Listing.run (readColumn p) (data R r) = Listing.graph (selected p R r) := by
  apply Real.by_mem
  intro z
  rw [← bit_one,← bit_one,listed,graph_spec,selected_bit]
  constructor
  · rintro ⟨t,b⟩
    obtain ⟨a,c⟩ := (column_rule _ _ _ _ _).mp b
    rwa [(index_spec h _ _).mp ⟨_,a⟩]
  intro e
  obtain ⟨t,l⟩ := (index_spec h (lo z) _).mpr rfl
  exact ⟨cp (indexAt p R r (lo z)) t,(column_rule _ _ _ _ _).mpr
    (by simp only [lo_cp,hi_cp]; exact ⟨l,e⟩)⟩

theorem selected_le (v : Recovers g R r) (l : TLe r X) (u : TLe X (g r))
    (h : Single p R r) : TLe (selected p R r) (g r) :=
  recover_tape v l u ⟨_,selected_graph h⟩

/-- Pointwise consumer on the actual recovered sample. It returns the
specific real and converts a single missed level to the donor's notion
of randomness, with no uniformization of recovery witnesses. -/
theorem at_sample {B : Real M} {q : Op M} {F : Real M → M.obj} {j : N M}
    (v : Recovers g R r) (l : TLe r X) (u : TLe X (g r)) (h : Single p R r)
    (d : Listing.run q (data B r) = Listing.graph X)
    (m : ¬OpenAt (Listing.run (pull q) (data B r)) j (selected p R r))
    (e : F X = degree (g r)) :
    TLe (selected p R r) (g r) ∧ MartinLof X (selected p R r) ∧ RandomBelow F X := by
  have c := selected_le v l u h
  have a := ((pull_spec d).2.2 _).mpr (fun z => m (z j))
  exact ⟨c,a,_,_,e,c,a⟩

end RR.Internal.Consumer
