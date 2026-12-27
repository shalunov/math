import IU891Suffix

/-! Prefix disintegration for the exact coded exhaustion, without
external choices of witnesses in the omitted tail. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k : N M}
variable {p x y B C E : M.obj}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000


variable {w : Table M}

theorem suffix_fixed (v : Valid w n) (l : k ≤ n) (a : At w k p) :
    Big M (suffix w n k p) (fun q => trunc k q = p) := by
  have d := (truncV (Num.const k) (V.root M)).eq (V.const p)
  obtain ⟨L,m⟩ := sep (tuples w n) d
  have e (q) (hq : At w n q) : M.mem q L ↔ trunc k q = p :=
    (m q).trans (and_iff_right ((mem_tuples w _ _).mpr hq))
  rw [event v l a e]
  apply (skip (B:=L) v (refl n) d (fun q hq => (finish w n L q).trans (e _ hq))
    (i:=k) _ l a).mpr
  · exact tup_ext w (truncate w a (refl k)) a (fun _ hm => trunc_read _ hm)
  intro j le hj y hy z hz
  have a₁ := truncate w (extend w hy (v _ hj).1 hz) (ll le (le_of_lt (next j)))
  have f := tup_ext w a₁ (truncate w hy le) (fun t ht => by
    rw [trunc_read _ ht,trunc_read _ ht,snoc_read _ _ (tll ht le)])
  rw [f]

theorem disintegrate (v : Valid w n) (l : k ≤ n) {P : M.obj → Prop}
    (d : D (base M) P) :
    Big M (wordLaw w n) P ↔ Big M (wordLaw w k) (fun p => Big M (suffix w n k p) P) := by
  obtain ⟨L,m⟩ := sep (tuples w n) d
  have e (q) (hq : At w n q) : M.mem q L ↔ P q :=
    (m q).trans (and_iff_right ((mem_tuples w _ _).mpr hq))
  obtain ⟨C,c⟩ := sep (tuples w k) (holdsD w (Num.const n) (V.const L) (Num.const k) (V.root M))
  have f (q) (hq : At w k q) : M.mem q C ↔ Holds w n L k q :=
    (c q).trans (and_iff_right ((mem_tuples w _ _).mpr hq))
  exact (event v (zle n) (empty_at w) e).trans
    ((compare_at v l (fun q hq => (f q hq).symm) (zle k) (empty_at w)).trans
      (event (valid_le v l) (zle k) (empty_at w)
        (fun q hq => (f q hq).trans (event v l hq e).symm)).symm)


variable {Y f g : M.obj}

def ConstantAt (w : Table M) (n : N M) (Y f : M.obj) (k : N M) (p y : M.obj) :=
  M.mem y Y ∧ Big M (suffix w n k p) (fun q => read M f q = y)

theorem constantD (w : Table M) (n : N M) (Y f : M.obj) {a : Γ → N M} {b c : Γ → M.obj}
    (d : Num A a) (e : V A b) (h : V A c) :
    D A (fun t => ConstantAt w n Y f (a t) (b t) (c t)) :=
  (h.mem (V.const Y)).and (bigD (suffixV w (Num.const _) d e)
    (((V.const f).rd (V.last _)).eq h.up))

theorem unique_conditional (v : Valid w n) (l : k ≤ n) (a : At w k p)
    (e : ConstantAt w n Y f k p x) (h : ConstantAt w n Y f k p y) : x = y := by
  have u := suffix_ultra v l a
  exact (big_const u).mp (u.combine e.2 h.2 fun _ _ s t => s.symm.trans t)

def chosen (w : Table M) (n : N M) (Y f y₀ : M.obj) (k : N M) (p : M.obj) :=
  pick y₀ (ConstantAt w n Y f k p)

theorem chosenV (w : Table M) (n : N M) (Y f y₀ : M.obj) {a : Γ → N M} {b : Γ → M.obj}
    (d : Num A a) (e : V A b) : V A (fun t => chosen w n Y f y₀ (a t) (b t)) :=
  V.pick (V.const _) (constantD w n Y f d.up e.up (V.last _))

def canonical (w : Table M) (n : N M) (Y f y₀ : M.obj) (k : N M) :=
  graphOn M (tuples w k) (chosen w n Y f y₀ k)

theorem canonical_maps (w : Table M) (n k : N M) (f : M.obj) (hy : M.mem y Y) :
    Maps M (tuples w k) Y (canonical w n Y f y k) := by
  apply maps_graph (chosenV _ _ _ _ _ (Num.const _) (V.root _))
  intro q _
  rcases (pick_iff y (ConstantAt w n Y f k q) _).mp rfl with z|z
  · exact z.1.1
  · unfold chosen
    rw [z.1]
    exact hy

def Factors (w : Table M) (n : N M) (f : M.obj) (k : N M) (g : M.obj) :=
  Big M (wordLaw w n) (fun q => read M f q = read M g (trunc k q))

theorem factors_iff (v : Valid w n) (l : k ≤ n)
    (b : Maps M (tuples w k) Y g) :
    Factors w n f k g ↔
      Big M (wordLaw w k) (fun p => ConstantAt w n Y f k p (read M g p)) := by
  unfold Factors
  rw [disintegrate v l (((V.const f).rd (V.root _)).eq
    ((V.const g).rd (truncV (Num.const _) (V.root _))))]
  apply big_congr (wordUltra (valid_le v l))
  intro q hq
  have a := (mem_tuples w _ _).mp hq
  have u := suffix_ultra v l a
  have s := suffix_fixed v l a
  unfold ConstantAt
  rw [and_iff_right (b.2 q hq)]
  exact ⟨fun z => u.combine s z fun _ _ e t => by rwa [e] at t,
    fun z => u.combine s z fun _ _ e t => by rwa [e]⟩

def Admits (w : Table M) (n : N M) (Y f : M.obj) (k : N M) :=
  k ≤ n ∧ Big M (wordLaw w k) (fun q => ∃ z, ConstantAt w n Y f k q z)

theorem admitsD (w : Table M) (n : N M) (Y f : M.obj) {a : Γ → N M} (d : Num A a) :
    D A (fun t => Admits w n Y f (a t)) :=
  (d.le (Num.const _)).and (bigD (suffixV w d (Num.const _) (V.const _))
    (D.ex (constantD w n Y f d.up.up (V.last A).up (V.last _))))

theorem shortest (v : Valid w n) (m : Maps M (tuples w n) Y f) (hy : M.mem y Y) :
    ∃ k, k ≤ n ∧ Maps M (tuples w k) Y (canonical w n Y f y k) ∧
      Factors w n f k (canonical w n Y f y k) ∧
      ∀ i, i < k → ∀ g, Maps M (tuples w i) Y g → ¬ Factors w n f i g := by
  have last : Admits w n Y f n := by
    refine ⟨refl _,(wordUltra v).all fun q hq => ⟨read M f q,m.2 q hq,?_⟩⟩
    have a := (mem_tuples w _ _).mp hq
    apply (suffix_ultra v (refl n) a).mono (suffix_fixed v (refl n) a)
    intro z hz eq
    have t := (mem_tuples w _ _).mp hz
    have r := tup_ext w (truncate w t (refl n)) t (fun _ hi => trunc_read _ hi)
    rw [← r,eq]
  obtain ⟨k,⟨l,u⟩,least⟩ := Machine.least (P:=Admits w n Y f)
    (admitsD w n Y f (Num.norm (V.root M))) ⟨n,last⟩
  have z := canonical_maps w n k f hy
  refine ⟨k,l,z,(factors_iff v l z).mpr ?_,?_⟩
  · apply (wordUltra (valid_le v l)).mono u
    rintro q hq ⟨t,ht⟩
    have eq := pick_spec (b:=y) ht (fun _ hz =>
      unique_conditional v l ((mem_tuples w _ _).mp hq) hz ht)
    rw [canonical,rd_graph (chosenV _ _ _ _ _ (Num.const _) (V.root _)) hq,chosen,eq]
    exact ht
  · intro i hi g hg e
    have r := le_of_lt (tll hi l)
    exact least i hi ⟨r,(wordUltra (valid_le v r)).mono
      ((factors_iff v r hg).mp e) fun _ _ h => ⟨_,h⟩⟩

end IU891.Ordered
