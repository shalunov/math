import CEPadLift
open IU16410 IU823FO Classical
noncomputable section
namespace CE321.Bridge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

def strip (k : N M) (x : M.obj) :=
  graph M M.omega fun i => if i = M.empty then x else singletonReal k
def stamp (k : N M) (x : M.obj) := IU311Internal.padReal M (strip k x)
theorem stamp_real (k : N M) (x : M.obj) : M.sub (stamp k x) M.omega :=
  (M.power_spec _ _).mp (IU311Internal.padReal_valid _)
theorem vstamp {n : Γ → N M} (a : Num A n) (d : V A f) :
    V A (fun i => stamp (n i) (f i)) := by
  unfold stamp strip singletonReal; apply IU311Internal.vPadReal; pf
theorem strip_read (k : N M) (x : M.obj) (i : N M) :
    read M (strip k x) i.v = if i.v = M.empty then x else singletonReal k :=
  read_graph (by pf) i.ok
theorem valid_strip (k : N M) (h : M.sub x M.omega ∨ x = blank M) :
    IU311Internal.Pad M (strip k x) := by
  apply (pad _).mpr; refine ⟨graph_canon _ (by pf),?_⟩
  intro i; rw [strip_read]; split
  · exact h
  exact .inl (single_real k)
theorem stamp_inj {i j : N M} (a : M.sub x M.omega ∨ x = blank M)
    (b : M.sub y M.omega ∨ y = blank M) (e : stamp i x = stamp j y) : i = j ∧ x = y := by
  have E := IU311Internal.padReal_inj (valid_strip i a) (valid_strip j b) e
  have atPos (k : N M) := congrArg (fun f => read M f k.v) E
  have H := atPos 1
  have G := atPos 0
  change read M (strip i x) (1 : N M).v = read M (strip j y) (1 : N M).v at H
  rw [strip_read,strip_read,ite_eq_right (show (1 : N M).v ≠ M.empty from one_ne M),ite_eq_right (show (1 : N M).v ≠ M.empty from one_ne M)] at H
  change read M (strip i x) (0 : N M).v = read M (strip j y) (0 : N M).v at G
  rw [strip_read,strip_read,ite_eq_left (show (0 : N M).v = M.empty from rfl),ite_eq_left (show (0 : N M).v = M.empty from rfl)] at G
  exact ⟨single_inj H,G⟩

def attach (k : N M) (a : M.obj) := img M (add M a (blank M)) (stamp k)
def writer (k : N M) (p : M.obj) :=
  graph M M.omega fun i =>
    stamp k (if i = M.empty then blank M else read M p (pred (asN M i)).v)
theorem vattach {n : Γ → N M} (a : Num A n) (d : V A f) :
    V A (fun i => attach (n i) (f i)) := by
  unfold attach; apply dimg (by pf); apply vstamp <;> pf
theorem vwriter {n : Γ → N M} (a : Num A n) (d : V A f) :
    V A (fun i => writer (n i) (f i)) := by
  unfold writer; apply dgraph (by pf); apply vstamp <;> pf
theorem mem_attach (k : N M) (a z : M.obj) : M.mem z (attach k a) ↔
    ∃ x, (M.mem x a ∨ x = blank M) ∧ z = stamp k x := by
  rw [attach,mem_img _ (vstamp (Num.const k) (V.root _))]
  simp only [mem_add]

theorem letter (h : Listed M a) (k : M.mem x a ∨ x = blank M) :
    M.sub x M.omega ∨ x = blank M :=
  k.imp_left fun t => (M.power_spec _ _).mp (h.1 _ t)

theorem attached (h : Listed M a) (k : N M) (r : M.sub x M.omega) :
    M.mem (stamp k x) (attach k a) ↔ M.mem x a := by
  rw [mem_attach]
  constructor
  · rintro ⟨y,hy,e⟩
    obtain ⟨_,rfl⟩ := stamp_inj (.inl r) (letter h hy) e
    exact hy.resolve_right fun e => real_blank M (show M.sub (blank M) M.omega from e ▸ r)
  exact fun t => ⟨_,.inl t,rfl⟩

theorem disjoint_tags {i j : N M} (h : Listed M a) (k : Listed M b)
    (t : M.mem x (attach i a)) (u : M.mem x (attach j b)) : i = j := by
  obtain ⟨z,p,rfl⟩ := (mem_attach _ _ _).mp t
  obtain ⟨y,q,e⟩ := (mem_attach _ _ _).mp u
  exact (stamp_inj (letter h p) (letter k q) e).1

theorem attach_inj (k : N M) (h : Listed M a) (t : Listed M b) (e : attach k a = attach k b) :
    a = b := by
  apply M.ext; intro x
  by_cases r : M.sub x M.omega
  · rw [← attached h k r,e,attached t k r]
  exact iff_of_false (fun u => r ((M.power_spec _ _).mp (h.1 _ u)))
    (fun u => r ((M.power_spec _ _).mp (t.1 _ u)))

theorem write_at (k : N M) (p : M.obj) (i : N M) :
    read M (writer k p) i.v =
      stamp k (if i.v = M.empty then blank M else read M p (pred i).v) := by
  unfold writer; rw [read_graph (by apply vstamp <;> pf) i.ok,asN_v]
theorem write_zero (k : N M) (p : M.obj) :
    read M (writer k p) (0 : N M).v = stamp k (blank M) := by rw [write_at,ite_eq_left (show (0 : N M).v = M.empty from rfl)]
theorem write_next (k : N M) (p : M.obj) (i : N M) :
    read M (writer k p) (S i).v = stamp k (read M p i.v) := by
  rw [write_at,ite_eq_right (show (S i).v ≠ M.empty from fun e => sn i (N.ext e)),pred_s]
theorem writer_tape (k : N M) (p : M.obj) : Tape M (writer k p) := by
  refine ⟨graph_canon _ (by apply vstamp <;> pf),?_⟩
  intro i; rw [write_at]; exact .inl (stamp_real _ _)
theorem write_name (k : N M) (h : Names M x a) : Names M (writer k x) (attach k a) := by
  refine ⟨writer_tape k x,?_⟩
  intro z; rw [mem_attach]
  constructor
  · rintro ⟨r,hx|rfl,rfl⟩
    · obtain ⟨_,i,rfl⟩ := (h.2 _).mp hx
      exact ⟨stamp_real _ _,S i,write_next _ _ _⟩
    exact ⟨stamp_real _ _,0,write_zero _ _⟩
  rintro ⟨_,i,rfl⟩
  rcases casesN i with rfl|⟨j,rfl⟩
  · exact ⟨_,.inr rfl,write_zero _ _⟩
  exact ⟨_,(h.1.2 j).imp_left (fun e => (h.2 _).mpr ⟨e,j,rfl⟩),write_next _ _ _⟩
theorem write_listed (k : N M) (h : Listed M a) : Listed M (attach k a) := by
  obtain ⟨_,t⟩ := name_exists h
  exact names_listed (write_name k t)

end CE321.Bridge
