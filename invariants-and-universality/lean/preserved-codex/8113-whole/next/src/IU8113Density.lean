import IU8113Tests

open IU16410 IU823FO IU821FO IU8111 Classical
noncomputable section
namespace IU8113
universe u
variable {M : Model.{u}} {F I : M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000


/-- Quantitative inner regularity from the internal continuous pieces
of the characteristic function. Two guard bits suffice. -/
theorem closed_extract (ad : AD M) {P : Real M → Prop} (d : Region M P) {k : N M}
    (h : ¬Thin P k) : ∃ W : Real M, Large W (S (S k)) ∧
      ∀ x, ¬OpenAt W 0 x → P x := by
  obtain ⟨B,s⟩ := sep (IU882.C M) (d (RV.view (V.root M)))
  have p (x : Real M) : M.mem x.v B ↔ P x := by
    rw [s,view_eq,and_iff_right ((IU882.C_spec _).mpr ⟨x,rfl⟩)]
  obtain ⟨R,t,a⟩ := indicator M B
  obtain ⟨G,g⟩ := best_pieces ad R
  let Q := fun i (U : Real M) => ∀ x, OpenAt U 0 x ↔ Env M G i x ∨ P x
  have q : ChoiceDef M Q := by
    intro Γ A i x u v
    apply D.allR
    let r := RV.view (V.last A)
    exact (openD v.up (Num.const _) r).iff ((envD G u.up r).or (d r))
  have ex (i) : ∃ U, Q i U := by
    obtain ⟨C,c⟩ := (g i).1
    obtain ⟨U,e⟩ := solo_open (P:=fun x => Env M G i x ∨ OpenAt C 0 x)
      (fun x => (openR _ _ x).or (openR _ _ x)) ((openO _ _).either (openO _ _))
    refine ⟨U,fun x => (e _).trans ?_⟩
    by_cases u : Env M G i x
    · exact iff_of_true (.inl u) (.inl u)
    obtain ⟨y,r,b⟩ := c x u
    exact or_congr Iff.rfl ((b 0).symm.trans ((a _ _ r).trans (p _)))
  obtain ⟨H,e⟩ := real_choice ad q ex
  obtain ⟨U,z,v⟩ := closed_inside (G:=H) ad (b:=k)
    (fun l => h (l.sub fun x r i => (e i x).mpr (.inr r)))
  obtain ⟨E,l,f⟩ := thin_residual ad t g (S (S k))
  let C := fun x => ¬OpenAt U 0 x
  have cd : Region M (fun x => ¬C x) := fun x => (openR U 0 x).neg.neg
  have co : Overt (fun x => ¬C x) := by
    unfold C
    simp only [not_not]
    exact openO _ _
  obtain ⟨W,j,b⟩ := retain (P:=C) ((large_iff _ _).mp z) l cd co
  refine ⟨W,j,fun x r => ?_⟩
  obtain ⟨w,y⟩ := b x r
  exact not_not.mp (fun no => y (f x (fun i => ((e i x).mp (v x w i)).resolve_right no)))

/-- Remove one very small exceptional open in the output coordinate.
Pullbacks of sufficiently small opens will then have a fixed bound. -/
def Outside (i m : N M) (W : Real M) :=
  ∃ E : Real M, Bound E m ∧ ∀ y, ¬OpenAt W 0 y →
    ∃ x, IU882.Gives y x i ∧ OpenAt E m x

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x : Γ → Real M}

theorem outsideD (a : Num A i) (b : Num A j) (w : RV A x) :
    D A (fun z => Outside (i z) (j z) (x z)) := by
  apply D.exR
  let E := RV.view (V.last A)
  apply D.and (boundD E b.up)
  apply D.allR
  let y := RV.view (V.last A.up)
  apply D.imp (openD w.up.up (Num.const _) y).neg
  apply D.exR
  let r := RV.view (V.last A.up.up)
  exact (IU882.dGives y.up r a.up.up.up).and (openD E.up.up b.up.up.up r)

theorem empty_bound (m : N M) : Bound (finiteOpen 0) m := empty_legal m

theorem trivial_outside (i m : N M) : ∃ W, Outside i m W := by
  obtain ⟨W,w⟩ := all_open M
  exact ⟨W,_,empty_bound m,fun _ h => (h (w _)).elim⟩

def Tends (i h b : N M) :=
  ∀ m, ∃ W : Real M, Outside i m W ∧ Below W h (S b)

theorem tendsD (a : Num A i) (b : Num A j) (c : Num A k) :
    D A (fun z => Tends (i z) (j z) (k z)) := by
  apply D.allN
  apply D.exR
  let w := RV.view (V.last A.up)
  exact (outsideD a.up.up (Num.norm (V.last A)).up w).and
    (belowD w b.up.up c.up.up.s)

theorem le_stretch (a b : N M) : a ≤ stretch a b := by
  apply D.ind (r:=fun i => a ≤ stretch a i) _ _ _ b
  · exact (Num.const a).le (stretchD (Num.const _) (Num.norm (V.root M)))
  · rw [stretch_zero]; exact refl _
  · intro i t; rw [stretch_s]; exact ll t (leP _ _)

theorem stable_cost (i h l : N M) :
    ∃ m, l ≤ m ∧ ∃ W, Outside i (S m) W ∧ Optimal (Outside i m) h W := by
  have t : Tends i h (pow h) := by
    intro m
    obtain ⟨W,w⟩ := trivial_outside i m
    exact ⟨W,w,fun ⟨_,p⟩ => nlt (reaches_le p) (next _)⟩
  obtain ⟨b,r,f⟩ := Machine.least (P:=Tends i h)
    (tendsD (Num.const _) (Num.const _) (Num.norm (V.root M))) ⟨_,t⟩
  have g : ∃ m, ∀ W, Outside i m W → ∃ n, Reaches W 0 h b n := by
    rcases casesN b with rfl|⟨a,rfl⟩
    · exact ⟨0,fun W _ => ⟨0,by unfold Reaches; rw [zero_stretch]; exact zle _⟩⟩
    obtain ⟨m,s⟩ := not_forall.mp (f a (next a))
    exact ⟨m,fun W w => not_not.mp (fun u => s ⟨W,w,u⟩)⟩
  obtain ⟨m,g⟩ := g
  let n := plus m l
  obtain ⟨W,w,u⟩ := r (S n)
  have mono {j k : N M} {Z : Real M} (e : j ≤ k) (a : Outside i k Z) :
      Outside i j Z := by
    obtain ⟨E,hE,z⟩ := a
    obtain ⟨D,d⟩ := mark_set (M:=M) (fun _ => Mark E k)
      (markD (RV.const _) (Num.const _) (Num.norm (V.root M)).hi)
    refine ⟨D,(bound_iff _ _).mpr ?_,fun x r => ?_⟩
    · intro v
      have q : charge D j v = charge E k v := by
        unfold charge
        apply congrArg count
        funext w
        simp only [Hit,d]
      rw [q]
      obtain ⟨a,rfl⟩ := apart e
      have t := (bound_iff _ _).mp hE v
      rw [stretch_assoc] at t
      exact ll (le_stretch _ _) t
    · obtain ⟨x,p,u⟩ := z x r
      exact ⟨x,p,by simpa only [OpenAt,d] using u⟩
  exact ⟨n,leQ _ _,W,w,mono (.inr (next _)) w,b,u,fun V v => g V (mono (leP _ _) v)⟩

def Pull (i : N M) (E : Real M) (y : Real M) :=
  ∃ x, IU882.Gives y x i ∧ OpenAt E 0 x

theorem pullD {z : Γ → Real M} (a : Num A i) (e : RV A x) (v : RV A z) :
    D A (fun t => Pull (i t) (x t) (z t)) := by
  apply D.exR
  let w := RV.view (V.last A)
  exact (IU882.dGives v.up w a.up).and (openD e.up (Num.const _) w)

def Shield (i h m : N M) (W : Real M) :=
  ∀ E : Real M, Cap E m 1 → Thin (fun y => OpenAt W 0 y ∧ Pull i E y) h

theorem shield_of_optimal (ad : AD M) {i m h : N M} {W : Real M}
    (v : Outside i (S m) W) (q : Optimal (Outside i m) (S (S h)) W) :
    Shield i h (S m) W := by
  intro E c
  apply byContradiction
  intro u
  obtain ⟨B,l,e⟩ := closed_extract ad (P:=fun y => OpenAt W 0 y ∧ Pull i E y)
    (fun r => (openR _ _ r).and (pullD (Num.const _) (RV.const _) r)) u
  obtain ⟨Z,z,d⟩ := shrink W 0 0 (openR B 0) (openO _ _)
  have t : Outside i m Z := by
    obtain ⟨L,b,g⟩ := v
    have a : Thin (OpenAt L (S m)) (S m) := ⟨_,b,fun _ => id⟩
    obtain ⟨H,j⟩ := mark_set (fun _ => Mark E 0)
      (markD (RV.const _) (Num.const _) (Num.norm (V.root M)).hi)
    have r : Thin (OpenAt E 0) (S m) := by
      refine ⟨H,(bound_iff _ _).mpr ?_,fun x y => by simpa only [OpenAt,j] using y⟩
      intro n
      apply ll _ (c n)
      apply stretch_mono
      exact (hit_count _ _ _).subset (hit_count _ _ _) (by
        rintro _ ⟨x,rfl,w,h,p,y⟩
        exact ⟨x,rfl,w,h,(j _ _).mp p,y⟩)
    obtain ⟨D,o,y⟩ := a.either r
    refine ⟨D,o,fun x f => ?_⟩
    by_cases w : OpenAt W 0 x
    · obtain ⟨r,s,p⟩ := (e x (fun g => f ((d x).mpr ⟨w,g⟩))).2
      exact ⟨r,s,y _ (.inr p)⟩
    obtain ⟨r,s,p⟩ := g x w
    exact ⟨r,s,y _ (.inl p)⟩
  apply (large_iff _ _).mp l
  exact (approximate_thin q t z).sub fun x a =>
    ⟨(e x a).1,fun f => a ((d x).mp f).2⟩

end IU8113
