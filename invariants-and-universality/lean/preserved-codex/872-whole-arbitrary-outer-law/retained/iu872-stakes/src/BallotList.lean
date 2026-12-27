import BallotStream

/-! Use the power-of-two ordinal as an internal list of precisely the
extensions of a given prefix. The list graph is constructed here. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section
local infixl:65 " ⊞ " => h.stakeAdd
local infix:50 " ≼ " => stakeLe
local infix:50 " ≺ " => stakeLt
local notation "Z" => h.bz
local notation "S" => h.bs
variable {a b c d i j k : BN M}
local notation "D₂" => h.stDouble
local notation "D₄" => h.stFour

variable {o x y p d' H : V} {f : h.BR o}

def WordAt (f : h.BR o) (j m : BN M) (p : V) :=
  ∀ i : BN M, i ≺ m → M.App p i.val (f (h.bp j i)).val

theorem word_eq (fp : M.IsFun p a.val M.two) (fy : M.IsFun y a.val M.two)
    (wp : h.WordAt f j a p) (wy : h.WordAt f j a y) : p = y := by
  apply h.fun_ext fp fy
  intro i hi v iv
  let l : BN M := ⟨i,(h.nat_props a.property).1 _ hi⟩
  exact h.app_unique fp (wp l hi) iv ▸ wy l hi

theorem word_pos (a i k : BN M) : a ⊞ i ≺ a ⊞ k ↔ i ≺ k := by
  rw [← h.st_sle,← h.st_succ,h.st_left,h.st_sle]

theorem word_index (sp : h.Spells o d' a f)
    (_fd : M.IsFun d' a.val M.two) (fp : M.IsFun p (a ⊞ k).val M.two) (dp : M.Sub d' p) :
    ∃ j, j ≺ h.brPow o k ∧ h.WordAt f j (a ⊞ k) p ∧
      ∀ l, l ≺ h.brPow o k → h.WordAt f l (a ⊞ k) p → l = j := by
  let P := fun i v => ∃ u, M.AddTrace a.val i u ∧ M.App p u v
  have eq (i : BN M) (v) : P i.val v ↔ M.App p (a ⊞ i).val v := by
    constructor
    · rintro ⟨_,e,r⟩
      exact h.st_val a i e ▸ r
    · exact fun r => ⟨_,h.st_trace _ _,r⟩
  obtain ⟨t,ft,et⟩ := h.function k.val M.two P (by unfold P AddTrace; zf_form) (by
    intro i hi
    let l : BN M := ⟨i,(h.nat_props k.property).1 _ hi⟩
    obtain ⟨v,hv,pv,u⟩ := fp.2 _ ((h.word_pos a l k).mpr hi)
    exact ⟨v,hv,(eq l _).mpr pv,fun w _ e => u _ ((eq l _).mp e)⟩)
  obtain ⟨j,hj,dig,un⟩ := h.digit_bound o k t ft
  refine ⟨j,hj,?_,?_⟩
  · intro i hi
    rcases h.st_lt_or i a with e|e
    · exact dp _ (sp.1 _ _ e)
    obtain ⟨l,rfl⟩ := h.st_diff e
    rw [sp.2]
    exact (eq l _).mp ((et _ _).mp (dig _ ((h.word_pos _ _ _).mp hi))).2.2
  · intro l hl y
    apply un l hl
    intro i hi
    have w := y _ ((h.word_pos a i k).mpr hi)
    rw [sp.2] at w
    exact (et _ _).mpr ⟨hi,h.digit_bit o l i,(eq i _).mpr w⟩

theorem spell_list (sp : h.Spells o d' a f) (fd : M.IsFun d' a.val M.two)
    (k : BN M) (bank : ∀ p, M.E p H ↔ M.IsFun p (a ⊞ k).val M.two ∧ M.Sub d' p) :
    ∃ g, Lists M g (h.brPow o k).val H ∧
      ∀ (j : BN M) p, M.App g j.val p → h.WordAt f j (a ⊞ k) p := by
  let P := fun j p => ∀ i, M.E i (a ⊞ k).val →
    ∃ w t, M.Enc h.pairTable j i w ∧ M.App f.g w t ∧ M.App p i t
  have eq (j : BN M) (p : V) : P j.val p ↔ h.WordAt f j (a ⊞ k) p := by
    constructor
    · intro test i hi
      obtain ⟨_,_,e,u,r⟩ := test _ hi
      obtain rfl := h.enc_val e (h.benc j i)
      obtain rfl := h.app_unique f.rt.1 u (f.app _)
      exact r
    · intro test i hi
      let l : BN M := ⟨i,(h.nat_props (a ⊞ k).property).1 _ hi⟩
      exact ⟨_,_,h.benc j l,f.app _,test l hi⟩
  obtain ⟨g,fg,eg⟩ := h.function (h.brPow o k).val H P (by unfold P Enc; zf_form) (by
    intro i hi
    let j : BN M := ⟨i,(h.nat_props (h.brPow o k).property).1 _ hi⟩
    obtain ⟨x,hx,t,dx⟩ := h.spell_tape sp fd j
    have fx := h.space_iff.mp hx
    obtain ⟨p,fp,px⟩ := h.dyadic_restrict (h.nat_props (a ⊞ k).property).1 fx
    have back (l v) (hl : M.E l (a ⊞ k).val) (xv : M.App x l v) : M.App p l v := by
      obtain ⟨w,_,pw,_⟩ := fp.2 _ hl
      exact h.app_unique fx (show M.App x l w from px _ pw) xv ▸ pw
    have dp : M.Sub d' p := by
      intro z hz
      obtain ⟨l,v,hl,_,rfl⟩ := fd.1 _ hz
      exact back l v (h.st_grow a k _ hl) (dx _ hz)
    have wp : h.WordAt f j (a ⊞ k) p := fun l hl => back _ _ hl (t _)
    exact ⟨p,(bank _).mpr ⟨fp,dp⟩,(eq j _).mpr wp,
      fun q hq a => h.word_eq ((bank _).mp hq).1 fp ((eq j _).mp a) wp⟩)
  refine ⟨g,⟨⟨fg,?_⟩,?_⟩,fun j p u => (eq j p).mp ((eg _ _).mp u).2.2⟩
  · intro i l p ip lp
    obtain ⟨hi,hp,pi⟩ := (eg _ _).mp ip
    obtain ⟨hl,_,pl⟩ := (eg _ _).mp lp
    obtain ⟨fp,dp⟩ := (bank _).mp hp
    obtain ⟨j,_,_,u⟩ := h.word_index sp fd fp dp
    let b : BN M := ⟨i,(h.nat_props (h.brPow o k).property).1 _ hi⟩
    let c : BN M := ⟨l,(h.nat_props (h.brPow o k).property).1 _ hl⟩
    exact congrArg Subtype.val ((u b hi ((eq b _).mp pi)).trans (u c hl ((eq c _).mp pl)).symm)
  · intro p hp
    obtain ⟨fp,dp⟩ := (bank _).mp hp
    obtain ⟨j,hj,e,_⟩ := h.word_index sp fd fp dp
    exact ⟨_,(eg _ _).mpr ⟨hj,hp,(eq j _).mpr e⟩⟩

end
end IU872.ZF.Ops.Model

