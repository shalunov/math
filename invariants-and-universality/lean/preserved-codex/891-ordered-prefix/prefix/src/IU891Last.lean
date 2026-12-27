import IU891Matching

/-! The last retained block matters at almost every previous prefix.
The canonical graph is selected from the original exhaustion. -/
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


variable {w : Table M} {f g Y : M.obj}

theorem suffix_step (v : Valid w n) (l : k < n) (hp : At w k p)
    {P : M.obj → Prop} (d : D (base M) P) :
    Big M (suffix w n k p) P ↔
      Big M (law w k) (fun x => Big M (suffix w n (S k) (snoc k p x)) P) := by
  obtain ⟨L,m⟩ := sep (tuples w n) d
  have e (q) (hq : At w n q) : M.mem q L ↔ P q :=
    (m q).trans (and_iff_right ((mem_tuples w _ _).mpr hq))
  rw [event v (le_of_lt l) hp e,step w v l hp]
  exact big_congr (v k l).2 fun _ hx => (event v (Sle.mpr l) (extend w hp (v k l).1 hx) e).symm

theorem suffix_end (v : Valid w n) (hp : At w n p) {P : M.obj → Prop} :
    Big M (suffix w n n p) P ↔ P p := by
  have u := suffix_ultra v (refl n) hp
  have a : Big M (suffix w n n p) (fun q => q = p) := by
    apply u.mono (suffix_fixed v (refl n) hp)
    intro q hq e
    have z := (mem_tuples w _ _).mp hq
    exact (tup_ext w (truncate w z (refl n)) z (fun _ hi => trunc_read _ hi)).symm.trans e
  exact ⟨fun b => (big_const u).mp (u.combine a b fun _ _ e h => e ▸ h),
    fun b => u.mono a fun _ _ e => e.symm ▸ b⟩

theorem one_more (v : Valid w (S k)) {P : M.obj → Prop} (d : D (base M) P) :
    Big M (wordLaw w (S k)) P ↔
      Big M (wordLaw w k) (fun q => Big M (law w k) (fun x => P (snoc k q x))) := by
  rw [disintegrate v (le_of_lt (next k)) d]
  apply big_congr (wordUltra (valid_le v (le_of_lt (next k))))
  intro q hq
  have a := (mem_tuples w _ _).mp hq
  rw [suffix_step v (next k) a d]
  exact big_congr (v k (next k)).2 fun _ hx => suffix_end v (extend w a (v _ (next k)).1 hx)

theorem admits_canonical (v : Valid w n) (hy : M.mem y Y) (a : Admits w n Y f k) :
    Factors w n f k (canonical w n Y f y k) := by
  apply (factors_iff v a.1 (canonical_maps w n k f hy)).mpr
  apply (wordUltra (valid_le v a.1)).mono a.2
  rintro q hq ⟨t,ht⟩
  have eq := pick_spec (b:=y) ht (fun _ hz =>
    unique_conditional v a.1 ((mem_tuples w _ _).mp hq) hz ht)
  rw [canonical,rd_graph (chosenV _ _ _ _ _ (Num.const _) (V.root _)) hq,chosen,eq]
  exact ht

def Matters (w : Table M) (k : N M) (g : M.obj) :=
  Big M (wordLaw w k) (fun p => ¬ ∃ z,
    Big M (law w k) (fun x => read M g (snoc k p x) = z))

theorem last_matters (v : Valid w n) (hk : k < n) (hy : M.mem y Y)
    (m : Maps M (tuples w (S k)) Y g) (a : Factors w n f (S k) g)
    (minimal : ∀ b, Maps M (tuples w k) Y b → ¬ Factors w n f k b) :
    Matters w k g := by
  have d : D (base M) (fun p => ∃ z,
      Big M (law w k) (fun x => read M g (snoc k p x) = z)) := by
    apply D.ex
    apply IU882.dBig
    exact ((V.const g).rd (snocV (Num.const k) (V.root M).up.up (V.last _))).eq
      (V.last (base M)).up
  have l := Sle.mpr hk
  have s := (wordUltra (valid_le v (le_of_lt hk)))
  rcases s.decide d with c|c
  · exfalso
    apply minimal _ (canonical_maps w n k f hy)
    apply admits_canonical v hy
    have e := (one_more (valid_le v l)
      (constantD w n Y f (Num.const (S k)) (V.root M) ((V.const g).rd (V.root M)))).mp
      ((factors_iff v l m).mp a)
    refine ⟨le_of_lt hk,s.combine c e ?_⟩
    rintro q hq ⟨z,t⟩ u
    have b := (v k hk).2
    have big : Big M (law w k) (fun x => ConstantAt w n Y f (S k) (snoc k q x) z) :=
      b.combine t u (fun _ _ eq r => eq ▸ r)
    obtain ⟨_,_,hz,_⟩ := b.witness big
    refine ⟨z,hz,?_⟩
    rw [suffix_step v hk ((mem_tuples w _ _).mp hq)
      (((V.const f).rd (V.root _)).eq (V.const z))]
    exact b.mono big (fun _ _ t' => t'.2)
  · exact c

def Avoids (w : Table M) (n : N M) (Y f : M.obj) :=
  ∀ y, M.mem y Y → Big M (wordLaw w n) (fun p => read M f p ≠ y)

def EndsAt (w : Table M) (n : N M) (Y f y : M.obj) (k : N M) :=
  k < n ∧ Maps M (tuples w (S k)) Y (canonical w n Y f y (S k)) ∧
    Factors w n f (S k) (canonical w n Y f y (S k)) ∧
    Matters w k (canonical w n Y f y (S k)) ∧
    ∀ i, i ≤ k → ∀ b, Maps M (tuples w i) Y b → ¬ Factors w n f i b

theorem last_block (v : Valid w n) (m : Maps M (tuples w n) Y f)
    (hy : M.mem y Y) (h : Avoids w n Y f) :
    ∃ k, EndsAt w n Y f y k := by
  obtain ⟨i,l,g,a,least⟩ := shortest v m hy
  rcases casesN i with eq|⟨k,eq⟩
  · subst i
    have z := g.2 M.empty ((mem_tuples w _ _).mpr (empty_at w))
    have u := wordUltra v
    obtain ⟨p,hp,t⟩ := u.witness (u.combine a (h _ z)
      (r:=fun _ => False) (by
        intro p hp e ne
        have q := truncate w ((mem_tuples w _ _).mp hp) (zle n)
        have b := tup_ext w q (empty_at w) (fun j hj => (lt0 j hj).elim)
        rw [b] at e
        exact ne e))
    exact t.elim
  · subst i
    exact ⟨k,Sle.mp l,g,a,last_matters v (Sle.mp l) hy g a (least k (next k)),
      fun _ hi => least _ (ltS.mpr hi)⟩

end IU891.Ordered
