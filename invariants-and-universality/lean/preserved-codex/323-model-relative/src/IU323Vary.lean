import IU323Shape
open IU16410 IU823FO Classical
noncomputable section
namespace IU323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : M.obj} {f g : Γ → M.obj}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500
variable {I : Type} [Finite I] {n : Nat}
variable {T : Type} {t : T} {G : CE.System T} {s r : Fin n → M.obj}

variable {o : Bool} {P : (Fin n → M.obj) → Prop}
def Point (M : Model.{u}) (s : Fin n → M.obj) :=
  (∀ i, Small M (s i)) ∧ Function.Injective s

def Level (M : Model.{u}) (o : Bool) (P : (Fin n → M.obj) → Prop) (a : M.obj) :=
  ∀ z, M.mem z a ↔ ∃ s, Point M s ∧ P s ∧ pack M o s = z

def Rule (M : Model.{u}) (G : CE.System T) (t : T) (P : (Fin n → M.obj) → Prop) :=
  ∀ s r, Point M s → Point M r → P s → (P r ↔ Relation M G t t s r)

theorem reserve_sub (h : Reserve M s a) (e : M.sub b a) : Reserve M s b := by
  intro x hx
  obtain ⟨y,hy,k⟩ := h _ hx
  exact ⟨_,fun w => hy (e _ w),k⟩

theorem change_point (hs : Point M s) (B : Set (Fin n)) (h : Reserve M s a)
    (u : Small M a) : Point M (replaceCol M s B a) := by
  have k : Reserve M s (un M a a) :=
    reserve_sub h (fun _ hy => (memUn.mp hy).elim id id)
  exact ⟨small_change hs.1 B u,fun _ _ e => hs.2 (cross_rows B k e)⟩

theorem vary (l : Level M o P a) (g : Rule M G t P) (hs : Point M s) (p : P s)
    {B : (shape M t s).E} {F : M.obj → M.obj} (d : V (base M) F)
    (sm : ∀ z, M.mem z b → Small M (F z))
    (inj : ∀ z w, M.mem z b → M.mem w b → F z = F w → z = w)
    (res : ∀ z w, M.mem z b → M.mem w b → Reserve M s (un M (F z) (F w)))
    (chg : ∀ z, M.mem z b → ∀ x, M.mem x (F z) →
      column M s x ≠ B.val ∧ (G.M _).q (col M t s x) = (G.M _).q B) :
    Emb M b a := by
  apply emb (vpack o (fun i => vchange s B.val i d))
  constructor
  · intro z hz
    have h := reserve_sub (b:=F z) (res z z hz hz) (fun _ k => memUn.mpr (.inl k))
    have u := change_point hs B.val h (sm z hz)
    exact (l _).mpr ⟨_,u,(g _ _ hs u p).mpr (change_rel (B:=B) h
      (fun x hx => (chg z hz x hx).2)),rfl⟩
  · intro z w hz hw e
    exact inj z w hz hw (M.ext _ _ fun x =>
      ⟨recover (res z w hz hw) (fun _ k => (chg _ hz _ k).1) e x,
       recover (res w z hw hz) (fun _ k => (chg _ hw _ k).1) e.symm x⟩)

def zeroCol (A : CE.Shape T) : A.E := ⊥

def Collapse (M : Model.{u}) (G : CE.System T) (t : T) (s : Fin n → M.obj) :=
  ∃ B : (shape M t s).E, B ≠ zeroCol (shape M t s) ∧ (G.M _).q B = ⊥

theorem bottomLower (l : Level M o P a) (g : Rule M G t P) (hs : Point M s) (p : P s)
    (h : Collapse M G t s) : Emb M (X M) a := by
  obtain ⟨B,u,k⟩ := h
  obtain ⟨r,hr,freshR⟩ := fresh (smSupport hs.1).2
  have dis {z x : M.obj} (hx : M.mem x (pushSet M r z)) : column M s x = ∅ := by
    obtain ⟨y,_,rfl⟩ := (memPush _).mp hx
    exact byContradiction fun e => freshR _ (support_ne.mpr e)
  apply vary l g hs p (B:=B) (vpush (V.const r) (V.root M))
  · exact fun _ hz => pushed _ (memX.mp hz).1.2
  · exact fun _ _ hz hw => push_inj hr (memX.mp hz).1 (memX.mp hw).1
  · intro z w _ _ x hx
    exact ⟨x,fun m => hx ((memUn.mp m).elim dis dis),rfl⟩
  · intro z _ x hx
    have e : col M t s x = zeroCol (shape M t s) := Subtype.ext (dis hx)
    exact ⟨fun j => u (Subtype.ext (j.symm.trans (dis hx))),by rw [e,k]; exact (G.M _).map_bot⟩

def cell (M : Model.{u}) (s : Fin n → M.obj) (B : Set (Fin n)) :=
  cut M (C M) (fun x => ∀ i, M.mem x (s i) ↔ i ∈ B)
theorem memCell {B : Set (Fin n)} : M.mem a (cell M s B) ↔ M.mem a (C M) ∧ column M s a = B := by
  unfold cell
  rw [cut_spec _ (by
    apply dAll; intro i
    apply D.iff (by fo)
    by_cases e : i ∈ B
    · exact (D.no _).neg.congr fun _ => by simp [e]
    · exact (D.no _).congr fun _ => by simp [e])]
  exact and_congr_right fun _ => ⟨Set.ext,fun e i => Set.ext_iff.mp e i⟩

theorem cellSmall (hs : Point M s) {B : Set (Fin n)} (h : B ≠ ∅) : Small M (cell M s B) :=
  ⟨fun _ hx => (memCell.mp hx).1,(smSupport hs.1).2.sub
    fun _ hx => support_ne.mpr (fun k => h ((memCell.mp hx).2.symm.trans k))⟩

/-- Move points with even indices. Odd indices in the very same occupied column
remain available as an infinite reserve. -/
def selected (M : Model.{u}) (U t z : M.obj) :=
  cut M U fun x => ∃ i : N M, M.mem i.v z ∧ read M t (ev i).v = x
theorem vsel (U t : M.obj) : V (base M) (selected M U t) := by
  unfold selected ev; apply vcut (V.const _); fd
theorem memSel {t z : M.obj} : M.mem a (selected M b t z) ↔
    M.mem a b ∧ ∃ i : N M, M.mem i.v z ∧ read M t (ev i).v = a := by
  unfold selected ev; apply cut_spec; fd

theorem switchLower (l : Level M o P a) (g : Rule M G t P) (hs : Point M s) (p : P s)
    {B D : (shape M t s).E} (bn : B ≠ zeroCol (shape M t s)) (e : B ≠ D) (q : (G.M _).q B = (G.M _).q D)
    (inf : ¬ FiniteIn M (cell M s B.val)) : Emb M (C M) a := by
  have sm := cellSmall hs (B:=B.val) (fun k => bn (Subtype.ext k))
  obtain ⟨f,hf,jf⟩ := stream sm.2 inf
  have inc (z : M.obj) : M.sub (selected M (cell M s B.val) f z) (cell M s B.val) :=
    fun _ hx => (memSel.mp hx).1
  have odd (z : M.obj) (i : N M) :
      ¬ M.mem (read M f (S (ev i)).v) (selected M (cell M s B.val) f z) := by
    intro h
    obtain ⟨_,j,_,m⟩ := memSel.mp h
    have w := congrArg div2 (jf _ _ m)
    rw [div_even,div_odd] at w
    exact nz (cp_inj w).2.symm
  have seen (z : M.obj) (i : N M) :
      M.mem (read M f (ev i).v) (selected M (cell M s B.val) f z) ↔ M.mem i.v z := by
    refine ⟨fun h => ?_,fun m => memSel.mpr ⟨hf _,i,m,rfl⟩⟩
    obtain ⟨_,j,hj,m⟩ := memSel.mp h
    have w := congrArg div2 (jf _ _ m)
    rw [div_even,div_even] at w
    exact (cp_inj w).1 ▸ hj
  apply vary l g hs p (B:=D) (vsel (cell M s B.val) f)
  · exact fun z _ => ⟨fun x hx => sm.1 x (inc _ _ hx),sm.2.sub (inc z)⟩
  · intro z w hz hw m; apply realExt hz hw; intro i
    rw [← seen z i,m,seen]
  · intro z w _ _ x _
    by_cases h : column M s x = B.val
    · exact ⟨read M f (S (ev 0)).v,fun j => (memUn.mp j).elim (odd z 0) (odd w 0),
        (memCell.mp (hf _)).2.trans h.symm⟩
    · exact ⟨x,fun j => h (memCell.mp ((memUn.mp j).elim (inc z x) (inc w x))).2,rfl⟩
  · intro z _ x hx
    have u := (memCell.mp (inc z x hx)).2
    have d : col M t s x = B := Subtype.ext u
    exact ⟨fun w => e (Subtype.ext (u.symm.trans w)),by rw [d,q]⟩

end IU323
