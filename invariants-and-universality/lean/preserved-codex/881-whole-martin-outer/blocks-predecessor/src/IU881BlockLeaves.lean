import IU881ObservationComparison
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

/-- Structural depth unrolls the fixed finite alphabet only. Times and
words throughout (including the complete prefixes) are elements of M. -/
def width (M : Model.{u}) : Nat → N M
  | 0 => 0
  | m+1 => S (width M m)

def belowWord : Nat → N M → N M → Prop
  | 0, a, c => c = a
  | m+1, a, c => belowWord m (extend a 0) c ∨ belowWord m (extend a 1) c

theorem belowD (m : Nat) (s : Num A i) (v : Num A j) :
    D A (fun t => belowWord m (i t) (j t)) := by
  induction m generalizing i with
  | zero => exact v.eq s
  | succ m ih => exact (ih (appendD s (Num.const 0))).or (ih (appendD s (Num.const 1)))

theorem depth_s (k : N M) (m : Nat) :
    plus k (width M (m+1)) = plus (S k) (width M m) := by rw [width,ps,sp]

theorem leaf_level (h : Level k a) (v : belowWord m a c) : Level (plus k (width M m)) c := by
  induction m generalizing k a with
  | zero =>
    rw [width,p0]
    exact (show c = a from v).symm ▸ h
  | succ m ih =>
    rw [depth_s]
    rcases v with u|u
    · exact ih (child h (.inl rfl)) u
    exact ih (child h (.inr rfl)) u

theorem leaf_sub (h : Level k a) (v : belowWord m a c) :
    M.sub (inputCell M c) (inputCell M a) := by
  induction m generalizing k a with
  | zero => rw [show c = a from v]; exact subId _
  | succ m ih =>
    have f (b : N M) (t : b = 0 ∨ b = 1) : M.sub (inputCell M (extend a b)) (inputCell M a) := by
      intro r u
      obtain ⟨e,p⟩ := (inputCell_spec _ _).mp u
      exact (inputCell_spec _ _).mpr ⟨e,((next_word h _ t).mp p).1⟩
    rcases v with u|u
    · exact subChain (ih (child h (.inl rfl)) u) (f _ (.inl rfl))
    exact subChain (ih (child h (.inr rfl)) u) (f _ (.inr rfl))

theorem real_leaf (m : Nat) (h : Level k a) (x : Real M) (v : InCyl x a) :
    belowWord m a (Cyl x (plus k (width M m))) := by
  induction m generalizing k a with
  | zero =>
    rw [width,p0,belowWord]
    exact ((canonical_word h x).mp v).symm
  | succ m ih =>
    rw [depth_s,belowWord]
    rcases two_bits x k with e|e
    · exact .inl (ih (child h (.inl rfl)) ((next_word h x (.inl rfl)).mpr ⟨v,e.symm⟩))
    exact .inr (ih (child h (.inr rfl)) ((next_word h x (.inr rfl)).mpr ⟨v,e.symm⟩))

theorem leaf_iff (m : Nat) (h : Level k a) (c : N M) :
    belowWord m a c ↔ Level (plus k (width M m)) c ∧ M.sub (inputCell M c) (inputCell M a) := by
  refine ⟨fun v => ⟨leaf_level h v,leaf_sub h v⟩,?_⟩
  rintro ⟨⟨x,rfl⟩,u⟩
  have g := u x.v ((inputCell_spec _ _).mpr ⟨(M.power_spec _ _).mpr x.sub,
    by rw [view_eq]; exact own _ _⟩)
  rw [inputCell_spec,view_eq] at g
  exact real_leaf m h x g.2

theorem leaf_disjoint (h : Level k a) {u v : N M} (e : belowWord m a u) (f : belowWord m a v)
    (ne : u ≠ v) (t : M.obj) : ¬ (M.mem t (inputCell M u) ∧ M.mem t (inputCell M v)) := by
  rintro ⟨p,q⟩
  exact ne (((canonical_word (leaf_level h e) _).mp ((inputCell_spec _ _).mp p).2).trans
    ((canonical_word (leaf_level h f) _).mp ((inputCell_spec _ _).mp q).2).symm)

def children (m : Nat) (a : N M) :=
  cut M M.omega (fun v => belowWord m a (asN M v))

theorem children_mem (m : Nat) (a c : N M) :
    M.mem c.v (children m a) ↔ belowWord m a c := by
  rw [children,mem_cut _ (belowD m (Num.const a) (Num.norm (V.root M))),asN_v,and_iff_right c.ok]

end IU881.Freeze.Block
