import IU823Functions
open IU16410
noncomputable section
namespace IU823FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 2500
variable {Γ Δ : Type u} {A : Ctx M Γ} {B : Ctx M Δ}
variable {p q : Γ → Prop} {f g : Γ → M.obj} {i j k : Γ → N M}

variable {a b c o t : Fn M} {F G W U : M.obj} {n m : N M}

/-- The list of the first n table values. -/
def Past (M : Model.{u}) (F : M.obj) (n : N M) (W : M.obj) :=
  ∀ x, M.mem x W ↔ ∃ i, i < n ∧ x = read M F i.v

/-- An internally finite straight-line derivation with one table per row.
Every row has an allowed opcode with arguments coming from strictly earlier
rows. The table is its full execution on the internal natural numbers. -/
def Runs (o : Fn M) (F : M.obj) (n : N M) :=
  ∀ i, i < n →
    let z := read M F i.v
    Graph (val M z) z ∧ ∃ W, Past M F i W ∧ Instruction o W (val M z)
def Proved (o t : Fn M) :=
  ∃ F n W, Runs o F n ∧ Past M F n W ∧ Table W t

theorem D.past (hf : V A f) (hn : Num A i) (hg : V A g) :
    D A (fun a => Past M (f a) (i a) (g a)) := by unfold Past; fg

theorem D.runs (ho : Inside o) (hf : V A f) (hn : Num A i) :
    D A (fun a => Runs o (f a) (i a)) := by
  unfold Runs
  apply D.allN; apply D.imp; · fd
  apply D.and; · fg
  apply D.ex; apply D.and
  · apply D.past <;> fg
  · apply D.insn (FnV.fixed ho) <;> fg

theorem D.proved {u : Γ → Fn M} (ho : Inside o) (hu : FnV A u) :
    D A (fun a => Proved o (u a)) := by
  unfold Proved
  apply D.ex; apply D.exN; apply D.ex; apply D.and
  · apply D.runs ho <;> fg
  apply D.and
  · apply D.past <;> fg
  exact D.table (V.last _) hu.up.up.up

theorem past_exists (M : Model.{u}) (F : M.obj) (n : N M) : ∃ W, Past M F n W := by
  obtain ⟨W,h⟩ := replace n.v (f:=read M F) (by exact (V.const F).rd (V.root _))
  refine ⟨W,fun x => (h x).trans ⟨?_,?_⟩⟩
  · rintro ⟨y,hy,rfl⟩
    have yn : M.mem y M.omega := by
      -- Ordinal closure of the model's least inductive set.
      suffices ∀ k : N M, M.mem y k.v → M.mem y M.omega from this _ hy
      intro k
      apply D.ind (r:=fun i => M.mem y i.v → M.mem y M.omega) _
        (fun h => (M.empty_spec _ h).elim) _ k
      · fg
      intro j ih h
      obtain ⟨v,hv,hv'⟩ := (M.union_spec _ _).mp h
      rcases (M.pair_spec _ _ _).mp hv with rfl|rfl
      · exact ih hv'
      · obtain rfl : y = j.v := ((M.pair_spec _ _ _).mp hv').elim id id
        exact j.ok
    exact ⟨⟨y,yn⟩,hy,rfl⟩
  · rintro ⟨i,h,rfl⟩; exact ⟨_,h,rfl⟩

theorem Table.mono (h : Table W t) (l : M.sub W U) : Table U t := by
  obtain ⟨s,u,v⟩ := h
  exact ⟨s,l _ u,v⟩

theorem Instruction.mono (h : Instruction o W t) (l : M.sub W U) : Instruction o U t := by
  rcases h with h|h|h|⟨f,hf,r⟩|⟨f,g,hf,hg,r⟩|⟨f,g,h,hf,hg,hh,r⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl ⟨f,hf.mono l,r⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨f,g,hf.mono l,hg.mono l,r⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨f,g,h,hf.mono l,hg.mono l,hh.mono l,r⟩))))

theorem row {i' : N M} (h : Runs o F n) (hk : m < n) (w : Past M G i' U)
    (d : read M F m.v = read M G i'.v)
    (l : ∀ j, j < m → ∃ k, k < i' ∧ read M F j.v = read M G k.v) :
    Graph (val M (read M G i'.v)) (read M G i'.v) ∧
      ∃ V, Past M G i' V ∧ Instruction o V (val M (read M G i'.v)) := by
  obtain ⟨a,W,b,c⟩ := h m hk
  rw [← d]
  refine ⟨a,U,w,c.mono ?_⟩
  intro x hx
  obtain ⟨j,hj,rfl⟩ := (b x).mp hx
  exact (w _).mpr (l j hj)

theorem seq_exists (M : Model.{u}) {f : N M → M.obj}
    (d : V (base M) (fun x => f (asN M x))) :
    ∃ G, ∀ i : N M, read M G i.v = f i := by
  obtain ⟨G,h⟩ := replace M.omega ((V.root _).ord d)
  refine ⟨G,fun i => pick_spec (p:=M.atPair G i.v) ((h _).mpr ⟨_,i.ok,by rw [asN_v]⟩) ?_⟩
  intro z hz
  obtain ⟨x,hx,e⟩ := (h _).mp hz
  obtain ⟨rfl,k⟩ := op_inj (M:=M) e
  rwa [asN_v] at k

theorem split_sum (a b x : N M) (h : x < plus a b) :
    x < a ∨ ∃ j, j < b ∧ x = plus a j := by
  apply D.ind (r:=fun k => x < plus a k → x < a ∨ ∃ j, j < k ∧ x = plus a j) _ _ _ b h
  · fd
  · rw [p0]; exact Or.inl
  intro k ih u
  rw [ps] at u
  rcases ltS.mp u with e|e
  · exact .inr ⟨_,next k,e⟩
  rcases ih e with l|⟨j,hj,r⟩
  · exact .inl l
  exact .inr ⟨_,ltS.mpr (.inr hj),r⟩

def offset (a x : N M) := pick 0 (fun j => x = plus a j)
theorem offset_eq (a j : N M) : offset a (plus a j) = j :=
  pick_spec (p:=fun k => plus a j = plus a k) rfl (fun _ e => cancel e.symm)

theorem merge (u : Runs o F n) (v : Runs o G m) (w : Past M F n W) (s : Past M G m U) :
    ∃ H T, Runs o H (plus n m) ∧ Past M H (plus n m) T ∧ M.sub W T ∧ M.sub U T := by
  obtain ⟨H,h⟩ := seq_exists M (f:=fun i => if i < n then read M F i.v
      else read M G (offset n i).v) (by
        apply V.ite; · fd
        · fd
        apply V.rd (V.const _); apply Num.v; unfold offset; apply Num.pick; fd)
  have l (i) (hi : i < n) : read M F i.v = read M H i.v := by rw [h,ite_eq_left hi]
  have r (i) : read M G i.v = read M H (plus n i).v := by
    rw [h,ite_eq_right (nlt (leP _ _)),offset_eq]
  obtain ⟨T,ht⟩ := past_exists M H (plus n m)
  refine ⟨H,T,?_,ht,?_,?_⟩
  · intro k hk
    obtain ⟨R,z⟩ := past_exists M H k
    rcases split_sum n m k hk with a|⟨j,hj,rfl⟩
    · exact row u a z (l _ a) (fun i hi => ⟨_,hi,l i (trans hi a)⟩)
    · exact row v hj z (r _) (fun i hi => ⟨_,strictR _ hi,r i⟩)
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := (w x).mp hx
    exact (ht _).mpr ⟨_,tll hj (leP _ _),l _ hj⟩
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := (s x).mp hx
    exact (ht _).mpr ⟨_,strictR _ hj,r j⟩
end IU823FO
