import FirstJump.Minima.Internal.Basic
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
open Classical Computes RR.Internal
set_option maxHeartbeats 3400000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {o a b c d f : Fn M}
variable {x y z r m U V W : Real M} {i j k n t s w : N M}

/-- A decidable mark at the canonical prefix says exactly that a stage has fired. -/
def Normal (U : Real M) :=
  ∀ j n r, stage U j n r ↔ Mark U j (Cyl r n)

/-- A stage family of clopens, effective on samples in its oracle. -/
structure Stages (y : Real M) (P : N M → N M → Real M → Prop) : Prop where
  localAt : ∀ j n, Local n (P j n)
  grow : ∀ j s n, s ≤ n → ∀ r, P j s r → P j n r
  program : Check (bit y) (fun i => P (lo i) (lo (hi i)) (sample (hi (hi i))))

variable {P : N M → N M → Real M → Prop}

theorem Stages.check (h : Stages y P) (f : Computes (bit y) a)
    (g : Computes (bit y) b) (d : Computes (bit y) c) :
    Check (bit y) (fun i => P (a i) (b i) (sample (c i))) := by
  simpa only [lo_cp,hi_cp] using h.program.pre (f.pair (g.pair d))

theorem Stages.realize (h : Stages y P) :
    ∃ U, TLe U y ∧ Normal U ∧ ∀ j n r, stage U j n r ↔ P j n r := by
  obtain ⟨U,d,e⟩ := check_real (h.check ident.left ident.right.left ident.right)
  have mark (j w) : Mark U j w ↔ P j (lo w) (sample w) := by
    simpa only [Mark,lo_cp,hi_cp] using e (cp j w)
  have eq (j n r) : Mark U j (Cyl r n) ↔ P j n r := by
    rw [mark,Cyl,lo_tab]
    have a := agreeCyl (sample_mem (Cyl r n))
    exact ⟨h.localAt _ _ _ _ (fun i t => (a i t).symm),h.localAt _ _ _ _ a⟩
  have q (j n r) : stage U j n r ↔ P j n r := by
    constructor
    · rintro ⟨w,l,v,t⟩
      exact h.grow j _ _ l r (h.localAt _ _ _ _ ((sample_mem w).same t) ((mark j w).mp v))
    exact fun p => ⟨_,by rw [Cyl,lo_tab];exact refl _,(eq j n r).mpr p,own _ _⟩
  exact ⟨U,d,fun j n r => (q j n r).trans (eq j n r).symm,q⟩

theorem Stages.pass (h : Stages y P)
    (paid : ∀ j n, stretch (size (P j n) n) (S j) ≤ pow n) (u : MartinLof y r) :
    ∃ j, ∀ n, ¬P j n r := by
  obtain ⟨U,d,_,e⟩ := h.realize
  have b : Budget U := by
    intro j n
    change stretch (size (stage U j n) n) (S j) ≤ pow n
    rw [show stage U j n = P j n from funext fun x => propext (e j n x)]
    exact paid j n
  obtain ⟨j,t⟩ := u _ _ (emitAllPC d) (registers U) b
  exact ⟨j,fun n p => t (stage_open _ ((e _ _ _).mpr p))⟩

/-- Padding both the trial number and word length avoids any bound on
the numerical size of redundant names for short cylinders. -/
def report (f : Fn M) (j n : N M) (r : Real M) :=
  ∃ t, t < n ∧ f (cp j t) = cp 1 (hi (f (cp j t))) ∧
    lo (hi (f (cp j t))) ≤ n ∧ InCyl r (hi (f (cp j t)))

theorem report_stages (q : Computes (bit y) f) : Stages y (report f) := by
  constructor
  · exact fun _ _ _ _ a ⟨t,h,u,v,w⟩ => ⟨t,h,u,v,w.transfer (a.mono v)⟩
  · exact fun _ _ _ l _ ⟨t,h,u,v,w⟩ => ⟨t,tll h l,u,ll v l,w⟩
  unfold report
  apply checkSome _ ident.right.left
  have p := q.ap (ident.left.left.pair ident.right)
  exact (Check.eq p ((kon 1).pair p.right)).both
    ((Check.le p.right.left ident.left.right.left).both
      (inCylPC ident.left.right.right p.right))

theorem UniformOpen.normalize (h : UniformOpen y U) :
    ∃ W, TLe W y ∧ Normal W ∧ ∀ j r, OpenAt W j r ↔ OpenAt U j r := by
  obtain ⟨f,d,e⟩ := h
  obtain ⟨W,g,t,l⟩ := (report_stages d).realize
  refine ⟨W,g,t,fun j r => ?_⟩
  rw [covered]
  constructor
  · rintro ⟨n,a⟩
    obtain ⟨i,_,u,_,v⟩ := (l _ _ _).mp a
    exact ⟨_,(e _ _).mpr ⟨i,u⟩,v⟩
  rintro ⟨w,p,c⟩
  obtain ⟨i,z⟩ := (e _ _).mp p
  refine ⟨plus (S i) (lo w),(l _ _ _).mpr ⟨i,tll (next _) (leP _ _),?_⟩⟩
  rw [z,hi_cp]
  exact ⟨rfl,leQ _ _,c⟩

theorem effectivelyClosed_iff {K : Real M → Prop} :
    EffectivelyClosed y K ↔ ∃ U, UniformOpen y U ∧ ∀ x, K x ↔ ¬OpenAt U 0 x := by
  constructor
  · rintro ⟨U,d,e⟩
    exact ⟨U,uniform_of_le d,e⟩
  rintro ⟨U,d,e⟩
  obtain ⟨W,t,_,q⟩ := d.normalize
  exact ⟨W,t,fun x => (e x).trans (not_congr (q _ _).symm)⟩

theorem Normal.check (h : Normal U) (d : TLe U y)
    (j : Computes (bit y) a) (n : Computes (bit y) b) (w : Computes (bit y) c) :
    Check (bit y) (fun i => stage U (a i) (b i) (sample (c i))) := by
  have z := Computes.tab (r:=fun i => bit (sample (c i))) n
    (samplePC (w.ap ident.left) ident.right)
  exact (Check.eq (Computes.ap d (j.pair z)) (kon 1)).congr fun _ =>
    bit_one.trans (h _ _ _).symm

theorem RandomMinimum.present (h : RandomMinimum y m) :
    ∃ U, TLe U y ∧ Normal U ∧ ¬OpenAt U 0 m ∧ ∀ z, ¬OpenAt U 0 z → LexLE m z := by
  obtain ⟨_,K,⟨U,d,e⟩,p,l⟩ := h
  obtain ⟨W,g,t,u⟩ := (uniform_of_le d).normalize
  have q (z) := (e z).trans (not_congr (u 0 z).symm)
  exact ⟨W,g,t,(q m).mp p,fun z a => l z ((q z).mpr a)⟩

end FirstJump.Minima.Internal
