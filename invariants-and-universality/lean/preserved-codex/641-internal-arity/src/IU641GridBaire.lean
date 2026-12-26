import IU641Lift
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


theorem through_start {r : M.obj} (d : DenseCode M r) (w : N M) :
    ∃ z, M.mem z (cantor M) ∧ Through M r z ∧
      ∀ i, i < lo w → (M.mem i.v z ↔ look w i ≠ 0) := by
  let R := constant M r
  have e (i : N M) : arr M R i = r := seq_read (constant_spec M r) _
  have a (i) : DenseCode M (arr M R i) := by rw [e]; exact d
  let u := iter w (progress M R M.empty)
  have h (n : N M) : Pre (extendWord M M.empty (u n)) (u (S n)) ∧
      M.mem (cp (hi n) (u (S n))).v (arr M R (lo n)) := by
    unfold u; rw [iter_succ _ (progress_step M R M.empty)]
    exact progress_spec a _ _ _
  have c : Chain u := by
    refine ⟨graph_exists ?_,fun n => tll (grow _ _) (h n).1.1,fun n => (prePut _ _).trans (h n).1⟩
    apply Num.iter (s:=fun _ => progress M R M.empty) (Num.const _) (Num.norm (V.root M))
    apply progress_step <;> fo
  obtain ⟨P,g⟩ := c.internal
  obtain ⟨z,t⟩ := sep M.omega (p:=fun x => lim (val M P) (asN M x) ≠ 0)
    (by unfold lim; fw)
  have eq (n : N M) : M.mem n.v z ↔ lim u n ≠ 0 := by
    rw [t,and_iff_right n.ok,asN_v,g.fun_eq]
  refine ⟨z,(M.power_spec _ _).mpr (fun _ b => ((t _).mp b).1),?_,?_⟩
  · intro n
    have b := (h (cp 0 n)).2
    rw [e,hi_cp] at b
    exact ⟨_,b,fun i hi => by rw [eq,c.readout hi]⟩
  · have l : u 0 = w := iter_zero _ (progress_step M R M.empty)
    intro i hi
    have a' := c.readout (n:=0) (i:=i) (by rw [l]; exact hi)
    rw [l] at a'
    rw [eq,a']

def box (M : Model.{u}) (w : N M) (x : M.obj) :=
  ∀ i j, cp i j < lo w → (digit M x i j ↔ look w (cp i j) ≠ 0)

theorem box_grid {x : M.obj} {w : N M}
    (e : ∀ i, i < lo w → (M.mem i.v x ↔ look w i ≠ 0)) :
    ∃ y, M.mem y (grid M) ∧ box M w y ∧ ∀ i j, digit M y i j ↔ M.mem (cp i j).v x := by
  obtain ⟨y,g⟩ := seq_exists (x:=channel M x) (channelV (V.const x) (by fo))
  have m : M.mem y (grid M) := by
    apply (space_spec _ _ _).mpr
    refine ⟨fun t => (g _).trans (by simp only [seq_read g]),?_⟩
    intro i; rw [seq_read g]
    exact (M.power_spec _ _).mpr fun _ h => ((channel_mem _ _ _ _).mp h).1
  have a (i j) : digit M y i j ↔ M.mem (cp i j).v x := by
    rw [digit,seq_read g,channel_mem,and_iff_right j.ok,asN_v]
  exact ⟨_,m,fun i j k => (a i j).trans (e _ k),a⟩

theorem box_nonempty (w : N M) : ∃ y, M.mem y (grid M) ∧ box M w y := by
  have a : Inside (look w) := graph_exists (by fw)
  obtain ⟨y,g,b,_⟩ := box_grid (x:=(tape (look w)).v) (w:=w) (fun i _ => a.spec.2 i)
  exact ⟨y,g,b⟩

theorem code_box (M : Model.{u}) (x : M.obj) (n : N M) : ∃ w, n ≤ lo w ∧ box M w x := by
  let f (z : N M) := if digit M x (lo z) (hi z) then (S (0 : N M)) else 0
  have hf : Inside f := graph_exists (by unfold f digit; fd)
  refine ⟨tab n f,by rw [lo_tab]; exact refl _,?_⟩
  intro i j l
  rw [lo_tab] at l
  rw [look_tab hf l]
  unfold f; rw [lo_cp,hi_cp]
  split
  next h => exact iff_of_true h (sn _)
  next h => exact iff_of_false h (fun k => k rfl)

theorem box_inside {x y : M.obj} {w : N M} {n : N M}
    (h : box M w x) (g : box M w y) (l : cp n n ≤ lo w) : Square M x y n := by
  intro i j hi hj
  have a : plus i j < plus n n := tll (strictR _ hj) (monoL _ (le_of_lt hi))
  have e : cp i j < lo w := tll (cp_lt a) l
  exact (h _ _ e).trans (g _ _ e).symm

theorem box_sub {x y : M.obj} {w : N M} (b : box M w x) (h : Square M x y (lo w)) :
    box M w y := fun i j e =>
  (h i j (llt (cpL _ _) e) (llt (cpR _ _) e)).symm.trans (b i j e)

theorem box_extend {x : M.obj} {w : N M} (b : box M w x) (n : N M) :
    ∃ t, Pre w t ∧ cp n n ≤ lo t ∧ box M t x := by
  obtain ⟨u,l,g⟩ := code_box M x (S (plus (lo w) (cp n n)))
  have a := llt (leP (lo w) (cp n n)) (next _)
  have e : lo (put w u) = lo u := by rw [size_put,stop,ite_eq_left (tll a l)]
  refine ⟨_,prePut w u,?_,?_⟩
  · rw [e]; exact ll (le_of_lt (ltS.mpr (leQ _ _))) l
  intro i j h
  rw [look_put h]
  split
  next k => exact b i j k
  next => exact g i j (e ▸ h)

def DefTest (M : Model.{u}) (p : N M → M.obj → Prop) :=
  ∀ {Δ : Type u} {C : Ctx M Δ} {i : Δ → N M} {x : Δ → M.obj},
    Num C i → V C x → D C (fun a => p (i a) (x a))

/-- Internal local Baire lemma for definable relatively dense open tests.
The parameters and the starting square may all be nonstandard. -/
theorem grid_baire {p : N M → M.obj → Prop} (hd : DefTest M p)
    {x : M.obj} (_hx : M.mem x (grid M)) (a : N M)
    (h : ∀ n y, M.mem y (grid M) → Square M x y a → ∀ m, ∃ z b,
      M.mem z (grid M) ∧ Square M y z m ∧
        ∀ u, M.mem u (grid M) → Square M z u b → p n u) :
    ∃ y, M.mem y (grid M) ∧ Square M x y a ∧ ∀ n, p n y := by
  let q (n : N M) (t : N M) := ∀ u, M.mem u (grid M) → box M t u → Square M x u a → p n u
  obtain ⟨r,e⟩ := sep M.omega (p:=fun z => q (lo (asN M z)) (hi (asN M z))) (by
    unfold q box Square digit
    unfold DefTest at hd
    repeat' first | with_reducible apply hd | fo6)
  have eq (n t : N M) : M.mem (cp n t).v r ↔ q n t := by
    rw [e,and_iff_right (N.ok _),asN_v,lo_cp,hi_cp]
  have dense : DenseCode M r := by
    intro n w
    by_cases ex : ∃ y, M.mem y (grid M) ∧ box M w y ∧ Square M x y a
    · obtain ⟨y,g,c,d⟩ := ex
      obtain ⟨z,b,_,g',f⟩ := h n y g d (lo w)
      obtain ⟨t,j,v,l⟩ := box_extend (box_sub c g') b
      exact ⟨_,j,(eq _ _).mpr fun _ hu o _ => f _ hu (box_inside l o v)⟩
    exact ⟨_,Pre.refl w,(eq _ _).mpr fun y g b l => (ex ⟨y,g,b,l⟩).elim⟩
  obtain ⟨w,j,b⟩ := code_box M x (cp a a)
  obtain ⟨z,_,u,l⟩ := through_start dense w
  obtain ⟨y,g,k,f⟩ := box_grid l
  have s := box_inside b k j
  refine ⟨y,g,s,?_⟩
  intro n
  obtain ⟨t,ht,v⟩ := u n
  exact (eq _ _).mp ht y g (fun i j r => (f i j).trans (v _ r)) s

end IU641.FO
