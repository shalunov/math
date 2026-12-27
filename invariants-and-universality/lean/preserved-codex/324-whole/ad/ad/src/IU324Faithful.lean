import IU324Columns
open IU16410 IU823FO Classical
open CE321 hiding space above
open IU322.Internal (hat space injection mem_hat mem_space roster_small roster_large)
noncomputable section
namespace IU324AD
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c x y z g F G J : M.obj} {f h : Γ → M.obj}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

variable {n w e l t r s i j L q c₀ : M.obj} {k : N M} {X : Form M}

/-- Countability is witnessed by a single model object on each actual
fiber of unordered inputs. Its restriction is the graph of an injection. -/
def CountableToOne (M : Model.{u}) (n c : M.obj) :=
  ∀ y, ∃ f, (∀ a, Domain M n a → read M c a = y → M.mem (read M f a) M.omega) ∧
    ∀ a b, Domain M n a → Domain M n b → read M c a = y → read M c b = y →
      read M f a = read M f b → a = b

def Distinguishes (X : Form M) := ∀ i j, M.mem i X.n.v → M.mem j X.n.v →
  (∀ y, M.mem y X.car → (M.mem i y ↔ M.mem j y)) → i = j

theorem distinguishes (p : Presents X w) (d : Distinct M X.n.v w) : Distinguishes X := by
  intro i j hi hj h
  apply d i j hi hj
  apply M.ext
  intro z
  by_cases u : M.sub z M.omega
  · have b := h _ (col_mem p u)
    rwa [mem_col,mem_col,and_iff_right hi,and_iff_right hj] at b
  · exact iff_of_false (fun hz => u ((M.power_spec _ _).mp ((p.1.2 _ hi).1 _ hz)))
      (fun hz => u ((M.power_spec _ _).mp ((p.1.2 _ hj).1 _ hz)))

theorem pin (h : Covers X L k) (d : Distinguishes X)
    (hi : M.mem i X.n.v) (hj : M.mem j X.n.v)
    (eq : read M (switch X L k a b r) i = read M (switch X L k a b s) j) : i = j := by
  apply d i j hi hj
  intro y hy
  obtain ⟨z,_,p⟩ := fixed_pixel h hy
  rw [← p a b r i hi,← p a b s j hj,eq]

theorem pinned (h : Covers X L k) (d : Distinguishes X) (a b r : M.obj) :
    Distinct M X.n.v (switch X L k a b r) :=
  fun _ _ hi hj => pin h d hi hj

def unordered (M : Model.{u}) (e n w : M.obj) := push M (liftTuple M e n w) n

theorem dunordered (e n : M.obj) (d : V A f) :
    V A (fun t => unordered M e n (f t)) := by
  unfold unordered liftTuple
  apply dpush
  · qo
  · exact V.const _

theorem recover_bits (p : Copy M e) (h : Covers X L k) (d : Distinguishes X)
    (ha : M.mem a X.car) (hb : M.mem b X.car) (ne : a ≠ b)
    (hr : M.sub r M.omega) (hs : M.sub s M.omega)
    (eq : unordered M e X.n.v (switch X L k a b r) =
      unordered M e X.n.v (switch X L k a b s)) : r = s := by
  have rows (i) (hi : M.mem i X.n.v) :
      read M (switch X L k a b r) i = read M (switch X L k a b s) i := by
    have hi' := pushed (liftTuple M e X.n.v (switch X L k a b r)) hi
    unfold unordered at eq
    rw [eq] at hi'
    obtain ⟨j,hj,aij⟩ := (push_iff _ _ _).mp hi'
    rw [lift_read _ _ hi,lift_read _ _ hj] at aij
    have ri := p.injective _ _ ((switch_tuple _ _ _ _ _ _).2 _ hi)
      ((switch_tuple _ _ _ _ _ _).2 _ hj) aij
    obtain rfl := pin h d hi hj ri
    exact ri
  have bits (u : N M) : M.mem u.v r ↔ M.mem u.v s := by
    have t : col M X.n.v (switch X L k a b r) (singletonReal (cp k u)) =
        col M X.n.v (switch X L k a b s) (singletonReal (cp k u)) := by
      apply M.ext
      intro i
      rw [mem_col,mem_col]
      exact and_congr_right fun hi => by rw [rows _ hi]
    rw [moving_col X L k ha hb,moving_col X L k ha hb] at t
    by_cases a' : M.mem u.v r <;> by_cases b' : M.mem u.v s <;>
      simp only [a',b',ite_true,ite_false,iff_self] at t ⊢
    · exact (ne t).elim
    · exact (ne t.symm).elim
  exact M.ext _ _ fun u => ⟨fun a' => (bits ⟨u,hr u a'⟩).mp a',
    fun b' => (bits ⟨u,hs u b'⟩).mpr b'⟩

theorem same_read (ha : M.mem a X.car) (hb : M.mem b X.car)
    (eq : read M q a = read M q b) (L : M.obj) (k : N M) (r s z : M.obj) :
    read M q (col M X.n.v (switch X L k a b r) z) =
    read M q (col M X.n.v (switch X L k a b s) z) := by
  by_cases u : ∃ j : N M, z = singletonReal (cp k j)
  · obtain ⟨j,rfl⟩ := u
    rw [moving_col X L k ha hb,moving_col X L k ha hb]
    split <;> split <;> first | rfl | exact eq | exact eq.symm
  apply congrArg
  apply M.ext
  intro i
  rw [mem_col,mem_col]
  refine and_congr_right fun hi => ?_
  rw [pixel X L k a b r _ hi,pixel X L k a b s _ hi]
  exact or_congr Iff.rfl (iff_of_false
    (fun ⟨j,hj,_⟩ => u ⟨j,hj⟩) (fun ⟨j,hj,_⟩ => u ⟨j,hj⟩))

/-- Internal Cantor diagonal. Even the diagonal argument uses a
separation instance of the same model. -/
theorem diagonal {v : M.obj → M.obj} (hv : V (base M) v)
    (rng : ∀ r, M.sub r M.omega → M.mem (v r) M.omega)
    (inj : ∀ r s, M.sub r M.omega → M.sub s M.omega → v r = v s → r = s) : False := by
  obtain ⟨f,_,ev⟩ := IU311Internal.map_exists (M.power M.omega) hv
  obtain ⟨r,hr⟩ := sep M.omega (p:=fun i => ∀ x, M.sub x M.omega →
    read M f x = i → ¬ M.mem i x) (by ob)
  have sb : M.sub r M.omega := fun i hi => ((hr i).mp hi).1
  have i := rng _ sb
  have e := ev r ((M.power_spec _ _).mpr sb)
  have no : ¬ M.mem (v r) r := fun h => ((hr _).mp h).2 r sb e h
  apply no
  refine (hr _).mpr ⟨i,fun x hx eq => ?_⟩
  rw [ev x ((M.power_spec _ _).mpr hx)] at eq
  rwa [inj x r hx sb eq]

def Faithful (X : Form M) (q : M.obj) :=
  ∀ x y, M.mem x X.car → M.mem y X.car → read M q x = read M q y → x = y

/-- The operation used here is the forward implication of the actual
tagged rule, specialized to its identity isomorphism. -/
theorem force_faithful (p : Copy M e) (d : Distinguishes X)
    (cnt : CountableToOne M X.n.v c₀)
    (idRule : ∀ w v, Presents X w → Presents X v →
      (∀ z : Real M, read M q (col M X.n.v w z.v) = read M q (col M X.n.v v z.v)) →
      read M c₀ (unordered M e X.n.v w) = read M c₀ (unordered M e X.n.v v)) :
    Faithful X q := by
  intro a b ha hb eq
  by_contra ne
  obtain ⟨L,k,h⟩ := X.small.cover
  let U := fun r => unordered M e X.n.v (switch X L k a b r)
  have dom (r) : Domain M X.n.v (U r) :=
    lift_domain p (switch_tuple _ _ _ _ _ _) (pinned h d _ _ _)
  have same (r) : read M c₀ (U r) = read M c₀ (U M.empty) :=
    idRule _ _ (switch_shape h ha hb _) (switch_shape h ha hb _)
      (fun z => same_read ha hb eq L k r M.empty z.v)
  obtain ⟨f,rf,fi⟩ := cnt (read M c₀ (U M.empty))
  exact diagonal (v:=fun r => read M f (U r))
    ((V.const f).rd (dunordered _ _ (dswitch _ _ _ _ _ (V.root M))))
    (fun r _ => rf _ (dom r) (same r)) (fun r s hr hs he =>
      recover_bits p h d ha hb ne hr hs (fi _ _ (dom r) (dom s) (same r) (same s) he))

end IU324AD
