import IU863Diagonal
import IU863CoverTransfer
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 4200
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}


namespace Labels
def col (r : Real M) (i : N M) :=
  tape (fun j => bit r (cp i j))

theorem colD {x : Γ → Real M} (v : RV A x) (u : Num A i) :
    RV A (fun t => col (x t) (i t)) := by
  apply FnV.tape
  exact bitD v.up (u.up.cp (Num.norm (V.last A)))

theorem col_bit (r : Real M) (i j : N M) : bit (col r i) j = bit r (cp i j) := by
  have u : Inside (fun j => bit r (cp i j)) :=
    graph_exists (bitD (RV.const r) ((Num.const i).cp (Num.norm (V.root M))))
  exact (u.bit_tape j).trans (bit_bool _ _)

theorem col_le (r : Real M) (i : N M) : TLe (col r i) r :=
  ((Computes.self (bitIn r)).ap ((Computes.kon i).pair Computes.ident)).cong
    (fun j => (col_bit r i j).symm)

theorem pack_entry (M : Model.{u}) (G : M.obj) :
    ∃ r : Real M, ∀ i, col r i = entry M G i := by
  let n := Num.norm (V.root M)
  obtain ⟨r,e⟩ := mark_set (fun i j => bit (entry M G i) j = 1)
    ((bitD (entryD (V.const _) n.lo) n.hi).eq (Num.const _))
  refine ⟨r,fun i => Real.by_mem (fun j => ?_)⟩
  rw [← bit_one,col_bit,← bit_one (a:=entry M G i)]
  exact bit_one.trans (e i j)

def Enumerate (A : M.obj) (n : N M) (r : Real M) :=
  (∀ i j, i < n → j < n → degree (col r i) = degree (col r j) → i = j) ∧
    ∀ z, M.mem z A ↔ ∃ i, i < n ∧ z = degree (col r i)

def Arity (M : Model.{u}) (A : M.obj) (n : N M) :=
  0 < n ∧ ∃ r, Enumerate A n r

theorem enumD {x : Γ → Real M} {f : Γ → M.obj}
    (u : V A f) (v : Num A i) (w : RV A x) :
    D A (fun a => Enumerate (f a) (i a) (x a)) := by
  unfold Enumerate
  repeat' first | with_reducible apply V.degree | with_reducible apply colD | fo5
  all_goals exact w.up.up

theorem arityD {f : Γ → M.obj} (u : V A f) (v : Num A i) :
    D A (fun a => Arity M (f a) (i a)) :=
  ((Num.const _).lt v).and (D.exR (r:=fun a y => Enumerate (f a) (i a) y)
    (enumD u.up v.up (RV.view (V.last _))))

variable {a : M.obj} {n : N M}

def first (M : Model.{u}) (n : N M) (G : M.obj) (i : N M) :=
  i < n ∧ ∀ j, j < i → read M G j.v ≠ read M G i.v

theorem dedup {G : M.obj} (h : Enumerates M n a G) :
    ∃ (k : N M) (e : M.obj),
      (∀ i j, i < k → j < k →
        read M G (val M e i).v = read M G (val M e j).v → i = j) ∧
      ∀ z, M.mem z a ↔ ∃ i, i < k ∧ z = read M G (val M e i).v := by
  have fi : LocalPred M (first M n G) := by
    intro Γ A i u
    unfold first; fd
  obtain ⟨e,he⟩ := counted fi ⟨n,fun _ d => d.1⟩
  have ev (i) (hi : i < n) : M.atPair G i.v (read M G i.v) ∧
      ∀ z, M.atPair G i.v z → z = read M G i.v := by
    obtain ⟨y,p,t⟩ := h.2.1 _ hi
    unfold IU823FO.read; rw [pick_spec p t]; exact ⟨p,t⟩
  refine ⟨count (first M n G),e,?_,?_⟩
  · intro i j hi hj eq
    apply he.1 i j hi hj
    exact anti ((total _ _).resolve_right (fun v => (he.has hi).2 _ v eq.symm))
      ((total _ _).resolve_right (fun v => (he.has hj).2 _ v eq))
  intro z
  constructor
  · intro hz
    obtain ⟨i,hi,p⟩ := h.2.2 _ hz
    obtain ⟨j,v⟩ := Machine.least (P:=fun j : N M => read M G j.v = z) (by fd)
      ⟨i,((ev _ hi).2 _ p).symm⟩
    have le : j ≤ i := (total _ _).resolve_right
      (fun l => v.2 _ l ((ev _ hi).2 _ p).symm)
    have fj : first M n G j :=
      ⟨llt le hi,fun t l q => v.2 t l (q.trans v.1)⟩
    obtain ⟨k,hk,ek⟩ := (he.2 _).mp fj
    exact ⟨k,hk,by rw [ek,v.1]⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨_,_,_,t,eq⟩ := h.1 _ (ev _ (he.has hi).1).1
    rwa [(op_inj (M:=M) eq).2]

theorem arity_exists (ad : AD M) (ha : a ≠ M.empty) (hf : FiniteSet (M:=M) a)
    (hd : ∀ z, M.mem z a → ∃ r : Real M, z = degree r) :
    ∃ n, Arity M a n := by
  obtain ⟨n,G,h⟩ := (finite_iff _).mp hf
  obtain ⟨k,e,inj,onto⟩ := dedup h
  let f := fun i => read M G (val M e i).v
  have t : ∀ i, ∃ r : Real M, i < k → f i = degree r := by
    intro i
    by_cases v : i < k
    · obtain ⟨r,u⟩ := hd _ ((onto _).mpr ⟨i,v,rfl⟩)
      exact ⟨r,fun _ => u⟩
    · exact ⟨view M M.empty,fun w => (v w).elim⟩
  obtain ⟨W,w⟩ := real_choice (P:=fun i r => i < k → f i = degree r) ad
    (by
      intro Γ A i x u v
      exact (u.lt (Num.const _)).imp (((V.const _).rd
        (Num.val (V.const _) u).v).eq (V.degree v))) t
  obtain ⟨r,v⟩ := pack_entry M W
  have eq (i) (hi : i < k) : f i = degree (col r i) := by rw [v]; exact w i hi
  refine ⟨k,?_,r,?_,?_⟩
  · apply Classical.byContradiction
    intro h0
    apply ha
    apply M.ext
    intro z
    refine ⟨fun hz => ?_,fun hz => (M.empty_spec z hz).elim⟩
    obtain ⟨i,l,_⟩ := (onto z).mp hz
    exact (h0 (llt (zle i) l)).elim
  · intro i j hi hj t
    exact inj i j hi hj ((eq i hi).trans (t.trans (eq j hj).symm))
  · intro z
    rw [onto]
    exact ⟨fun ⟨i,l,p⟩ => ⟨i,l,p.trans (eq i l)⟩,
      fun ⟨i,l,p⟩ => ⟨i,l,p.trans (eq i l).symm⟩⟩

end Labels

end IU863
end
