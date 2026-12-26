import IU862NativeAvoidance
import J821Greedy

/-! The complement-tail test for a free ultrafilter, using only the
checked §8.2.1 category game on the very same membership model. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU862.Native
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

def tailBits (k : N M) (a : Real M) (i : N M) :=
  if i < k then bit a i else bx (bit a i) 1

def tailFlip (k : N M) (a : Real M) := tape (tailBits k a)

theorem tailBits_inside (k : N M) (a : Real M) : Inside (tailBits k a) := by
  apply graph_exists
  unfold tailBits bit
  fw

theorem tailFlip_def {Γ : Type u} {A : Ctx M Γ} {a : Γ → Real M}
    (k : N M) (h : RV A a) : RV A (fun t => tailFlip k (a t)) := by
  apply FnV.tape
  unfold tailBits
  unfold FnV Num
  have e :
      (fun z : Γ × M.obj =>
        (if asN M z.2 < k then bit (a z.1) (asN M z.2) else bx (bit (a z.1) (asN M z.2)) 1).v) =
      (fun z : Γ × M.obj =>
        if asN M z.2 < k then (bit (a z.1) (asN M z.2)).v else (bx (bit (a z.1) (asN M z.2)) 1).v) := by
    funext z
    split <;> simp only [*]
  change V A.up (fun z =>
    (if asN M z.2 < k then bit (a z.1) (asN M z.2) else bx (bit (a z.1) (asN M z.2)) 1).v)
  rw [e]
  let i := Num.norm (V.last A)
  exact V.ite (i.lt (Num.const k)) (h.up.bit.call i).v
    (((h.up.bit.call i).bx (Num.const 1)).v)

theorem tailFlip_bit (k i : N M) (a : Real M) : bit (tailFlip k a) i = tailBits k a i := by
  rw [tailFlip,(tailBits_inside k a).bit_tape]
  unfold tailBits
  split
  · exact bit_bool _ _
  · unfold bx
    by_cases h : bit a i = 0 <;> simp [h,nz]

theorem tailFlip_invol (k : N M) (a : Real M) : tailFlip k (tailFlip k a) = a := by
  apply Real.by_bit
  intro i
  rw [tailFlip_bit,tailBits,tailFlip_bit,tailBits]
  by_cases l : i < k
  · simp only [l,ite_true]
  · simp only [l,ite_false,bxlaw,bit_bool]

theorem tailFlip_agree (k : N M) {a b : Real M} {n : N M}
    (h : Agree a b n) : Agree (tailFlip k a) (tailFlip k b) n := by
  intro i hi
  rw [tailFlip_bit,tailFlip_bit,tailBits,tailBits,h i hi]

theorem tailFlip_agree_start (k : N M) (a : Real M) : Agree a (tailFlip k a) k := by
  intro i h
  rw [tailFlip_bit,tailBits,ite_eq_left h]

/-- Strengthen a prefix to place one entire cylinder in a specified
open row. The prefix may initially have nonbinary numerical digits. -/
theorem extension_in_open {B a : Real M} {j w : N M}
    (wa : InCyl a w) (oa : OpenAt B j a) :
    ∃ v, Pre w v ∧ lo w < lo v ∧ InCyl a v ∧
      ∀ b : Real M, InCyl b v → OpenAt B j b := by
  obtain ⟨t,mt,hat⟩ := oa
  let n := S (plus (lo w) (lo t))
  have e : lo w < n := llt (leP _ _) (next _)
  obtain ⟨h,k⟩ := through wa e
  refine ⟨put w (Cyl a n),prePut _ _,by rwa [k],h,fun b hb => ⟨t,mt,?_⟩⟩
  apply hat.transfer
  apply (h.same hb).mono
  rw [k]
  exact ll (leQ _ _) (.inr (next _))

def TailExtension (B : Real M) (k j w v : N M) :=
  Pre w v ∧ lo w < lo v ∧
    ∀ a : Real M, InCyl a v → OpenAt B j a ∧ OpenAt B j (tailFlip k a)

theorem tail_extension_exists {B : Real M} (dense : Dense B) (k j w : N M) :
    ∃ v, TailExtension B k j w v := by
  obtain ⟨a,aw,ao⟩ := dense j w
  obtain ⟨v,pre,lt,av,hs⟩ := extension_in_open aw ao
  obtain ⟨b,hb,bo⟩ := dense j (Cyl (tailFlip k a) (lo v))
  have td := tailFlip_agree k (agreeCyl hb)
  rw [tailFlip_invol] at td
  have bv := av.transfer td
  obtain ⟨t,mark,bt⟩ := bo
  let n := S (plus (lo v) (lo t))
  have len : lo v < n := llt (leP _ _) (next _)
  obtain ⟨i,ii⟩ := through bv len
  refine ⟨put v (Cyl (tailFlip k b) n), pre.trans (prePut _ _),by rw [ii]; exact trans lt len, ?_⟩
  intro z hz
  refine ⟨hs z (hz.down (prePut _ _)),t,mark,?_⟩
  apply bt.transfer
  have g := tailFlip_agree k (i.same hz)
  rw [tailFlip_invol] at g
  apply g.mono
  rw [ii]
  exact ll (leQ _ _) (.inr (next _))

theorem dTailExtension {Γ : Type u} {A : Ctx M Γ} {j w v : Γ → N M} (B : Real M) (k : N M)
    (dj : Num A j) (dw : Num A w) (dv : Num A v) :
    D A (fun t => TailExtension B k (j t) (w t) (v t)) := by
  refine (D.pre dw dv).and ((dw.lo.lt dv.lo).and ?_)
  apply D.allR
  let a := RV.view (V.last A)
  exact (inCylD a dv.up).imp
    ((openD (RV.const B) dj.up a).and (openD (RV.const B) dj.up (tailFlip_def k a)))

def tailStep (B : Real M) (k j w : N M) :=
  pred (ShiftedIndex (fun v x => TailExtension B k (lo (asN M x)) (hi (asN M x)) v) (cp j w).v)

theorem tailStep_def (B : Real M) (k : N M) : Step (tailStep B k) := by
  intro Γ A j w dj dw
  unfold tailStep
  apply Num.pred
  apply numShiftedIndex
    (P:=fun v x => TailExtension B k (lo (asN M x)) (hi (asN M x)) v)
  · intro Γ C i p v u
    exact dTailExtension B k (Num.norm u).lo (Num.norm u).hi v
  · exact (dj.cp dw).v

theorem tailStep_spec {B : Real M} (dense : Dense B) (k j w : N M) :
    TailExtension B k j w (tailStep B k j w) := by
  let P := fun v x => TailExtension B k (lo (asN M x)) (hi (asN M x)) v
  have df : EnumDef M P := fun i c => dTailExtension B k (Num.norm c).lo (Num.norm c).hi i
  have someIndex : CodeRange P (cp j w).v := by
    unfold CodeRange P
    rw [asN_v,lo_cp,hi_cp]
    exact tail_extension_exists dense k j w
  obtain ⟨n,hn,e⟩ := shifted_index_on_range df someIndex
  unfold tailStep
  change TailExtension B k j w (pred (ShiftedIndex P (cp j w).v))
  rw [e,pred_s]
  have q := hn.1
  unfold P at q
  simpa only [asN_v,lo_cp,hi_cp] using q

/-- One definable start-preserving fusion meets the actual sole category
bank for both the point and its tail-complement partner. -/
theorem meet_bank_with_tail_flip {B : Real M} (dense : Dense B) (k w : N M) :
    ∃ a, InCyl a w ∧ AllOpen B a ∧ AllOpen B (tailFlip k a) := by
  let t := iter w (tailStep B k)
  have dt : Step (tailStep B k) := tailStep_def B k
  have ht : Inside t := by
    apply graph_exists
    exact Num.iter (s:=fun _ => tailStep B k) (Num.const w) (Num.norm (V.root M))
      (dt (Num.norm (V.last _).up) (Num.norm (V.last _)))
  have steps (i : N M) : TailExtension B k i (t i) (t (S i)) := by
    change TailExtension B k i (t i) (iter w (tailStep B k) (S i))
    rw [iter_succ _ dt]
    exact tailStep_spec dense k i (t i)
  have c : Chain t := ⟨ht,fun j => (steps j).2.1,fun j => (steps j).1⟩
  let a := tape (lim t)
  have inside : Inside (lim t) := by
    obtain ⟨G,e⟩ := ht.repr
    unfold lim
    rw [e]
    apply graph_exists
    fpure
  have ha (n : N M) : InCyl a (t n) := by
    intro i h
    change bit (tape (lim t)) i = bool (look (t n) i)
    rw [inside.bit_tape,c.readout h]
  have zero : t 0 = w := iter_zero _ dt
  refine ⟨a,by simpa only [zero] using ha 0,fun j => ?_,fun j => ?_⟩
  · exact ((steps j).2.2 _ (ha (S j))).1
  · exact ((steps j).2.2 _ (ha (S j))).2


theorem first_bit_one {a : Real M} : bit a (0 : N M) = 1 ↔ M.mem (0 : N M).v a.v := by
  unfold bit
  by_cases h : M.mem (0 : N M).v a.v <;> simp [h,Ne.symm nz]

theorem tailFlip_mem_iff (k i : N M) (a : Real M) (hi : ¬ i < k) :
    M.mem i.v (tailFlip k a).v ↔ ¬ M.mem i.v a.v := by
  have e := tailFlip_bit k i a
  rw [tailBits,ite_eq_right hi] at e
  unfold bit at e
  by_cases p : M.mem i.v a.v <;> by_cases q : M.mem i.v (tailFlip k a).v <;>
    simp [p,q,bx,nz,Ne.symm nz] at e ⊢

theorem big_nonmember_of_nonfull {U s : M.obj} (u : IU882.Ultra M M.omega U)
    (sub : M.sub s M.omega) (h : ¬ M.mem s U) :
    IU882.Big M U fun x => ¬ M.mem x s := by
  rcases u.2.2.2.2 _ sub with k|⟨B,hB,b⟩
  · exact (h k).elim
  · exact ⟨B,hB,b⟩

theorem tailFlip_reverses_ultra {U : M.obj} (u : IU882.Ultra M M.omega U) (free : PointFree M U)
    (k : N M) (a : Real M) : M.mem (tailFlip k a).v U ↔ ¬ M.mem a.v U := by
  let b := tailFlip k a
  have small : IU882.Big M U (fun x => ¬ M.mem x k.v) := by
    have e := avoids_finite_indices u free (P:=fun i x => i.v = x)
      (fun i x => i.v.eq x) (fun _ _ _ h t => h.symm.trans t) k
    exact u.mono e fun x hx z w => z ⟨x,hx⟩ w rfl
  have opposite (x : M.obj) (hx : M.mem x M.omega) (ht : ¬ M.mem x k.v) :
      M.mem x b.v ↔ ¬ M.mem x a.v := tailFlip_mem_iff k ⟨x,hx⟩ a ht
  constructor
  · intro bU aU
    have h := u.combine ((u.big_iff b.sub).mpr bU) ((u.big_iff a.sub).mpr aU)
      (r:=fun x => M.mem x b.v ∧ M.mem x a.v) (fun _ _ => And.intro)
    obtain ⟨_,_,FalseH⟩ := u.witness (u.combine small h (r:=fun _ => False)
      (fun x hx e z => (opposite x hx e).mp z.1 z.2))
    exact FalseH
  · intro na
    apply Classical.byContradiction
    intro nb
    have h := u.combine (big_nonmember_of_nonfull u b.sub nb) (big_nonmember_of_nonfull u a.sub na)
      (r:=fun x => ¬ M.mem x b.v ∧ ¬ M.mem x a.v) (fun _ _ => And.intro)
    obtain ⟨_,_,FalseH⟩ := u.witness (u.combine small h (r:=fun _ => False)
      (fun x hx e z => z.1 ((opposite x hx e).mpr z.2)))
    exact FalseH

def omegaIndicator (M : Model.{u}) (U x : M.obj) : M.obj :=
  if M.mem x U then M.omega else M.empty

theorem omega_indicator_total (U : M.obj) :
    ∃ R, Typed M R ∧ Total M R ∧
      ∀ a b : Real M, Rel R a b → (bit b 0 = 1 ↔ M.mem a.v U) := by
  let F := omegaIndicator M U
  have vf : V (base M) F :=
    V.ite ((V.root M).mem (V.const U)) (V.const M.omega) (V.const M.empty)
  have m (x : M.obj) : M.mem (F x) (IU882.C M) := by
    apply (M.power_spec _ _).mpr
    unfold F omegaIndicator
    split
    · exact fun _ => id
    · exact fun y h => (M.empty_spec y h).elim
  obtain ⟨R,hr,h⟩ := IU882.realize (IU882.C M) (IU882.C M) F vf (fun x _ => m x)
  refine ⟨R,?_,?_,?_⟩
  · intro q hq
    obtain ⟨x,hx,hq⟩ := (hr.1 q).mp hq
    obtain ⟨a,ha⟩ := (IU882.C_spec _).mp hx
    obtain ⟨b,hb⟩ := (IU882.C_spec _).mp (hr.2 _ hx)
    subst x
    exact ⟨a,b,by simpa only [hb] using hq⟩
  · intro a
    have ha := (IU882.C_spec _).mpr ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := (IU882.C_spec _).mp (hr.2 _ ha)
    refine ⟨b,?_⟩
    unfold Rel
    rw [← hb]
    exact (hr.1 _).mpr ⟨_,ha,rfl⟩
  · intro a b hab
    obtain ⟨x,hx,eq⟩ := (hr.1 _).mp hab
    obtain ⟨q,t⟩ := op_inj eq
    rw [h _ hx,← q] at t
    rw [first_bit_one,t]
    unfold F omegaIndicator
    by_cases k : M.mem a.v U <;> simp [k,(0 : N M).ok,M.empty_spec]

/-- Genuine internal AD rules out a free ultrafilter on this model's actual
omega. Only the category strategy already proved in §8.2.1 is reused. -/
theorem no_free_omega_of_ad (ad : AD M) : NoFreeOmega M := by
  intro U u free
  obtain ⟨R,_,totalR,bitR⟩ := omega_indicator_total (M:=M) U
  obtain ⟨s,hs,win⟩ := cat_strategy ad totalR
  obtain ⟨B,dense,good⟩ := (both_banks hs).2
  have memlaw (a : Real M) (ha : AllOpen B a) :
      bit (answer s a) 0 = 1 ↔ M.mem a.v U := by
    have r := win _ _ (left_in hs a) (right_in hs a) (follows_II hs a)
    rw [reads_input hs (good _ ha)] at r
    exact bitR a (answer s a) r
  obtain ⟨a,_,ha,_⟩ := meet_bank_with_tail_flip dense 0 0
  obtain ⟨k,hk⟩ := stable_bit hs (good _ ha) (0 : N M)
  obtain ⟨b,hb,hB,hF⟩ := meet_bank_with_tail_flip dense k (Cyl a k)
  have eb := agreeCyl hb
  have ef : Agree a (tailFlip k b) k := fun i h =>
    (eb i h).trans (tailFlip_agree_start k b i h)
  have z : M.mem (tailFlip k b).v U ↔ M.mem b.v U := by
    rw [← memlaw _ hB,← memlaw _ hF,hk _ eb,hk _ ef]
  have q := z.symm.trans (tailFlip_reverses_ultra u free k b)
  exact (fun h => (q.mp h) h) (q.mpr (fun h => (q.mp h) h))


/-- The entire reverse-order clause of §8.6.2, on any internal carrier. -/
theorem printed_reverse_strict_of_ad (ad : AD M) :
    ∃ L, IU882.Ultra M (IU882.Deg M) L ∧ IU882.Martin M L ∧
      ∀ Y W, IU882.Ultra M Y W → (∀ x, ¬ M.mem (M.pair x x) W) →
        ∃ T, TensorLaw M (IU882.Deg M) Y L W T ∧
          IU882.Strict M (ProdObj M (IU882.Deg M) Y) T (IU882.Deg M) L := by
  obtain ⟨L,l,m⟩ := IU882.martins_law ad
  refine ⟨L,l,m,fun Y W w free => ?_⟩
  obtain ⟨T,t⟩ := tensor_exists l w
  have avoid := avoids_enumerations_of_no_free_omega w
    ((pointFree_iff_no_singleton w).mpr free) (no_free_omega_of_ad ad)
  exact ⟨T,t,reverse_strict_of_enumeration_avoidance ad l m w avoid t⟩

theorem absorption_iff_of_sections
    {L W T : M.obj} (ad : AD M) (l : IU882.Ultra M (IU882.Deg M) L)
    (m : IU882.Martin M L) (w : IU882.Ultra M (IU882.Deg M) W)
    (t : TensorLaw M (IU882.Deg M) (IU882.Deg M) W L T)
    (uniform : IU882.Strict M (IU882.Deg M) L (IU882.Deg M) W → UniformSections M W L) :
    IU882.Strict M (IU882.Deg M) L (IU882.Deg M) W ↔
      IU882.Projects M (ProdObj M (IU882.Deg M) (IU882.Deg M)) T (IU882.Deg M) L ∧
      IU882.Projects M (IU882.Deg M) L (ProdObj M (IU882.Deg M) (IU882.Deg M)) T := by
  have free : PointFree M L := by
    intro p
    apply (IU882.cone_big l m ((V.root M).eq (V.const p)).neg).mpr
    by_cases hp : M.mem p (IU882.Deg M)
    · obtain ⟨a,rfl⟩ := (IU882.deg_spec _).mp hp
      obtain ⟨b,escape⟩ := IU882.escape a
      exact ⟨b,fun x hx eq => escape (hx.trans ((degree_eq _ _).mp eq).1)⟩
    · exact ⟨IU882.blank M,fun x _ eq => hp (eq ▸ (IU882.deg_spec _).mpr ⟨x,rfl⟩)⟩
  exact absorption_iff_of_sections_and_avoidance ad l m w t uniform
    (avoids_enumerations_of_no_free_omega l free (no_free_omega_of_ad ad))

end IU862.Native
end
