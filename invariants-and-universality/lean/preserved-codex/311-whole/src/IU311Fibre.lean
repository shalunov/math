import IU311InternalLocalSupport
import IU311InternalOrdinalSequences
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000


variable {Γ : Type u} {A : Ctx M Γ}
  {I ar L e n a b S w F : Γ → M.obj}

theorem cAct {t : Γ → M.obj} (he : V A e) (hn : V A n) (ht : V A t) :
    V A (fun v => act M (e v) (n v) (t v)) :=
  vTab hn (he.up.rd (ht.up.rd (V.last _)))

theorem cUnary (hs : V A S) : V A (fun v => unary M (S v)) :=
  vTab (V.const _) hs.up

theorem cellSupportD (hI : V A I) (har : V A ar) (hL : V A L) (he : V A e)
    (hw : V A w) (hf : V A F) :
    D A (fun v => Support M (I v) (ar v) (L v) (e v) (w v) (F v)) := by
  unfold Support InList Seen
  repeat' first | with_reducible apply cAct | with_reducible apply dVector | step311

theorem cellEmitsD (hL : V A L) (he : V A e) (hn : V A n) (ha : V A a) (hb : V A b)
    (hs : V A S) (hw : V A w) :
    D A (fun v => Emits M (L v) (e v) (n v) (a v) (b v) (S v) (w v)) := by
  unfold Emits
  repeat' first | with_reducible apply cUnary | step311

theorem cellBlockD (hI : V A I) (har : V A ar) (hL : V A L) (he : V A e)
    (hn : V A n) (ha : V A a) (hb : V A b) (hf : V A F) (hw : V A w) :
    D A (fun v => Block M (I v) (ar v) (L v) (e v) (n v) (a v) (b v) (F v) (w v)) := by
  unfold Block
  repeat' first | with_reducible apply cellSupportD | with_reducible apply cellEmitsD | step311

/-- A finite tuple is active if its underlying set is exactly a support in this cell. -/
def Active (M : Model.{u}) (I ar L e n a b x : M.obj) :=
  ∃ w, Block M I ar L e n a b (Values M x) w

theorem cellActiveD {x : Γ → M.obj} (hI : V A I) (har : V A ar) (hL : V A L) (he : V A e)
    (hn : V A n) (ha : V A a) (hb : V A b) (hx : V A x) :
    D A (fun v => Active M (I v) (ar v) (L v) (e v) (n v) (a v) (b v) (x v)) := by
  unfold Active
  apply D.ex
  exact cellBlockD hI.up har.up hL.up he.up hn.up ha.up hb.up (vValues hx.up) (V.last _)

/-- The exceptional set uses only relative topology. Pointwise
agreement on all surviving tuples follows from these intrinsic tests. -/
def Around (M : Model.{u}) (d x : M.obj) (R : M.obj → Prop) :=
  ∃ U, OpenRel M d M.empty U ∧ M.mem x U ∧
    Residual M d M.empty (fun y => M.mem y U → R y)

def RegularAt (M : Model.{u}) (d : M.obj) (R : M.obj → Prop) (x : M.obj) :=
  (R x → Around M d x R) ∧ (¬ R x → Around M d x (fun y => ¬ R y))

theorem around_residual {d : M.obj} {R : M.obj → Prop} (bp : FibreBP M d M.empty R) :
    Residual M d M.empty (fun x => R x → Around M d x R) := by
  obtain ⟨U,ho,hu⟩ := bp
  exact hu.mono fun _ _ eq hit => ⟨_,ho,eq.mp hit,hu.mono fun _ _ e => e.mpr⟩

theorem stable_generic {d : M.obj} {R : M.obj → Prop} (bp : MarkedBP M d M.empty)
    (dr : D (base M) R) : Residual M d M.empty (RegularAt M d R) :=
  (around_residual (bp R dr)).and (around_residual (bp _ dr.neg))

theorem stable_patch {d x : M.obj} {R : M.obj → Prop} (cat : CategoryRules M d M.empty)
    (hx : ArrayOn M d x) (good : RegularAt M d R x) (hit : R x) :
    ∃ l : N M, ∀ y, ArrayOn M d y → RegularAt M d R y → cylinder M d l x y → R y := by
  obtain ⟨U,ho,hxu,hu⟩ := good.1 hit
  obtain ⟨a,_,ad,l,localU⟩ := ho _ ⟨hx,empty_sub _⟩ hxu
  refine ⟨l,fun y hy gy cy => ?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨V,hv,hyv,neg⟩ := gy.2 no
  have hyu := localU y ⟨hy,empty_sub _⟩ (fun i hi => cy i (ad _ hi))
  obtain ⟨b,sb,bd,m,bu⟩ := ho y ⟨hy,empty_sub _⟩ hyu
  obtain ⟨c,sc,cd,k,cv⟩ := hv y ⟨hy,empty_sub _⟩ hyv
  obtain ⟨p,mp,kp⟩ : ∃ p, m ≤ p ∧ k ≤ p := by
    rcases split_lt m k with e|e
    · exact ⟨_,le_of_lt e,refl _⟩
    · exact ⟨_,refl _,e⟩
  let Dm := plusSet M b c
  let W := cut M (Boards M d) (cylinder M Dm p y)
  have spec (z) (hz : Fits M d M.empty z) : M.mem z W ↔ cylinder M Dm p y z :=
    (mem_cut _ (by board311) _).trans (and_iff_right ((mem_boards _ _).mpr hz.1))
  have patch : Patch M d M.empty W := by
    refine ⟨fun z hz hw => ⟨_,sb.union sc,fun i hi =>
      ((plus_mem _ _ _ _).mp hi).elim (bd i) (cd i),p,fun v hv' c' =>
      (spec _ hv').mpr (fun i hi j hj => ((spec _ hz).mp hw i hi j hj).trans (c' i hi j hj))⟩,
      y,⟨hy,empty_sub _⟩,(spec _ ⟨hy,empty_sub _⟩).mpr (fun _ _ _ _ => Iff.rfl)⟩
  obtain ⟨z,hz,hw,pos,neg'⟩ := meet_two cat patch hu neg
  have cc := (spec _ hz).mp hw
  exact neg' (cv _ hz (fun _ h _ k' => cc _ ((plus_mem _ _ _ _).mpr (.inr h)) _ (tll k' kp)))
    (pos (bu _ hz (fun _ h _ m' => cc _ ((plus_mem _ _ _ _).mpr (.inl h)) _ (tll m' mp))))

end IU311Internal
