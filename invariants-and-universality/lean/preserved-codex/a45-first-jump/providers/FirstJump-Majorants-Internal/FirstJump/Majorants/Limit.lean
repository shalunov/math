import FirstJump.Majorants.Oscillation
/-! The limsup representative exists on every internal tape. A single small
code covers nonconvergence simultaneously for every h. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal Computes Consumer Chart Rounding Energy Cubical
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {X Y : Γ → Real M}
variable {m n x y z w a c h d l r s t p q : N M} {E b U Z α β : Real M} {f g : Fn M}

variable {lev : Fn M} {G : Γ → Fn M} {I J : Γ → N M}

def Stable (g : Fn M) (x : Real M) := ∀ h q a, ¬Oscillates g h q a x

theorem oscD (v : FnV A G) (h : Num A i) (q : Num A j) (a : Num A k) (x : RV A X) :
    D A (fun z => Oscillates (G z) (i z) (j z) (k z) (X z)) := by
  let n := (Num.norm (V.last A)).up
  let m := Num.norm (V.last A.up)
  let t := quoteD v.up.up h.up.up x.up.up m q.up.up
  exact (D.allN (D.exN ((n.le m).and (t.hi.le a.up.up)))).and
    (D.allN (D.exN ((n.le m).and (a.up.up.lt t.lo))))

theorem small_exception (ad : AD M) (v : Brackets g) (u : Coherent g) (c : Cube g) :
    ∃ B, Small B ∧ ∀ x, ¬AllOpen B x → Stable g x := by
  let F := fun i : N M => Oscillates g (lo i) (lo (hi i)) (hi (hi i))
  have d : ChoiceDef M F := fun i x => oscD (FnV.fixed v.inside) i.lo i.hi.lo i.hi.hi x
  let P := fun x => ∃ i, F i x
  have p : Region M P := fun x => D.exN (d (Num.norm (V.last _)) x.up)
  have e (k : N M) : Thin P k := thin_sum ad d (fun _ => osc_thin v u c _ _ _ _)
  obtain ⟨G,r⟩ := real_choice ad (P:=fun k => Cost P k)
    (fun i x => IU821FO.costD (F:=fun _ => P) (fun _ z => p z) i i x) e
  let n := Num.norm (V.root M)
  obtain ⟨B,z⟩ := mark_set (fun k w => Mark (entry M G k) k w)
    (markD (entryD (V.const _) n.lo) n.lo n.hi)
  refine ⟨B,(small_iff _).mpr ?_,?_⟩
  · intro k m
    have t : stage B k m = stage (entry M G k) k m := by
      funext x
      simp only [stage,z]
    change stretch (size (stage B k m) m) k ≤ _
    rw [t]
    exact (bound_iff _ _).mp (r k).1 m
  intro x y h q a j
  have w : P x := ⟨cp h (cp q a),by simpa only [F,lo_cp,hi_cp] using j⟩
  apply y
  intro k
  obtain ⟨w,l,e⟩ := (r k).2 x w
  exact ⟨w,(z _ _).mpr l,e⟩

def TailBound (g : Fn M) (h : N M) (x : Real M) (q a : N M) :=
  ∃ n, ∀ m, n ≤ m → lo (quote g h x m q) ≤ a

def limDigit (g : Fn M) (h : N M) (x : Real M) (q : N M) :=
  minim (TailBound g h x q)

def limit (g : Fn M) (x : Real M) (i : N M) :=
  let a := limDigit g (lo i) x (hi i)
  cp a (S a)

theorem tailD (v : FnV A G) (h : Num A i) (x : RV A X) (q : Num A j) (a : Num A k) :
    D A (fun z => TailBound (G z) (i z) (X z) (j z) (k z)) := by
  let n := (Num.norm (V.last A)).up
  let m := Num.norm (V.last A.up)
  exact D.exN (D.allN ((n.le m).imp ((quoteD v.up.up h.up.up x.up.up m q.up.up).lo.le a.up.up)))

theorem digitD (v : FnV A G) (h : Num A i) (x : RV A X) (q : Num A j) :
    Num A (fun z => limDigit (G z) (i z) (X z) (j z)) :=
  minD (P:=fun z => TailBound (G z) (i z) (X z) (j z))
    (tailD v.up h.up x.up q.up (Num.norm (V.last A)))

theorem limitD (v : FnV A G) (x : RV A X) : FnV A (fun z => limit (G z) (X z)) :=
  let n := Num.norm (V.last A)
  let c := digitD v.up n.lo x.up n.hi
  c.cp c.s

theorem digit_spec (v : Inside g) (c : Cube g) (h : N M) (x : Real M) (q : N M) :
    Machine.Smallest (TailBound g h x q) (limDigit g h x q) :=
  min_spec (P:=TailBound g h x q) (fun a => tailD (FnV.fixed v) (Num.const _)
    (RV.const _) (Num.const _) a) ⟨pow q,0,fun _ _ => c _ _⟩

theorem digit_often (v : Inside g) (c : Cube g) (h : N M) (x : Real M) (q : N M) :
    Often (fun m => limDigit g h x q ≤ lo (quote g h x m q)) := by
  intro n
  rcases casesN (limDigit g h x q) with e|⟨a,e⟩
  · exact ⟨n,refl _,by rw [e];exact zle _⟩
  apply Classical.byContradiction
  intro b
  have y : a < limDigit g h x q := by rw [e];exact next _
  apply (digit_spec v c h x q).2 a y
  refine ⟨n,fun m i => (total _ _).resolve_right (fun t => b ⟨m,i,?_⟩)⟩
  rw [e]
  exact Sle.mpr t

theorem limit_cube (v : Inside g) (c : Cube g) (x : Real M) : Cube (limit g x) := by
  intro h p
  obtain ⟨i,_,u⟩ := digit_often v c h x p 0
  rw [limit,lo_cp,hi_cp,lo_cp]
  exact ll u (c _ _)

theorem limit_brackets (v : Brackets g) (c : Cube g) (x : Real M) : Brackets (limit g x) := by
  refine ⟨(limitD (A:=base M) (FnV.fixed v.inside) (RV.const x)).internal M.empty,?_,?_⟩
  · intro i n
    simp only [limit,lo_cp,hi_cp]
    exact refl _
  intro i p q
  obtain ⟨n,d⟩ := (digit_spec v.inside c i x q).1
  obtain ⟨m,r,t⟩ := digit_often v.inside c i x p n
  simp only [limit,lo_cp,hi_cp]
  exact ll (stretch_mono _ t) (ll (v.coherent _ _ _)
    (stretch_mono _ (ll (v.narrow _ _) (monoS (d m r)))))

/-- Interval overlap at every requested common precision, eventually. -/
def Converges (g : Fn M) (x : Real M) :=
  ∀ h q, ∃ n, ∀ m, n ≤ m →
    lo (quote g h x m q) ≤ hi (limit g x (cp h q)) ∧
    lo (limit g x (cp h q)) ≤ hi (quote g h x m q)

theorem converges (v : Inside g) (c : Cube g) (s : Stable g α) : Converges g α := by
  intro h q
  obtain ⟨n,r⟩ := (digit_spec v c h α q).1
  have d : ∃ k, ∀ m, k ≤ m → limDigit g h α q ≤ hi (quote g h α m q) := by
    apply Classical.byContradiction
    intro b
    rcases casesN (limDigit g h α q) with e|⟨a,e⟩
    · exact b ⟨0,fun _ _ => by rw [e];exact zle _⟩
    apply s h q a
    constructor
    · intro k
      apply Classical.byContradiction
      intro y
      apply b
      refine ⟨k,fun m t => ?_⟩
      rw [e]
      exact Sle.mpr ((split_lt _ _).resolve_right (fun w => y ⟨m,t,w⟩))
    intro k
    obtain ⟨m,t,u⟩ := digit_often v c h α q k
    rw [e] at u
    exact ⟨m,t,Sle.mp u⟩
  obtain ⟨k,t⟩ := d
  refine ⟨plus n k,fun m l => ?_⟩
  simp only [limit,hi_cp,lo_cp]
  exact ⟨ll (r m (ll (leP _ _) l)) (.inr (next _)),t m (ll (leQ _ _) l)⟩

theorem dominates_everywhere (v : Family E lev b g) (h n : N M) (x : Real M) :
    Lower (limit g x) h (size (Fiber E b (Chart.record g) h n x) n) n := by
  intro p
  obtain ⟨l,t⟩ := (digit_spec v.valid.inside v.cube h x p).1
  let m := plus n l
  have e := fiber_mass E b (Chart.record g) h x (leP n l)
  have d := v.dominates h x m (ev m) (refl _) p
  have k := ll (v.valid.narrow (slot h x m) p) (monoS (t m (leQ _ _)))
  simp only [limit,hi_cp,lo_cp]
  apply cancel_stretch (n:=ev m)
  rw [stretch_swap,stretch_swap _ n]
  apply ll (stretch_mono _ e)
  rw [stretch_swap]
  apply ll (stretch_mono _ d)
  exact stretch_mono _ (stretch_mono _ k)

end FirstJump.Majorants.Internal
