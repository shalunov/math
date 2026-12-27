import IU1772SignedZero
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}

/-! A tagged extension of an arbitrary ground bank on S by a distinct
coordinate i. The tag for the old side is D, the tag at i is i ∈ D. -/

variable {S : ZFSet.{u}}

def Pick (D S i U A C j x : ZFSet.{u}) :=
  (j ∈ S ∧ ∃ a ∈ U, x = pair D a ∧ pair j a ∈ A) ∨
  (j = i ∧ ∃ a ∈ C, x = pair i a)

def Tagged (M R O i j x y : ZFSet.{u}) :=
  ComparePairs M x y fun _ a _ b =>
    (j = i → pair a b ∈ O) ∧ (j ≠ i → AtLe R j a b)

def taggedPool (D i U C : ZFSet.{u}) := prod {D} U ∪ prod {i} C
def taggedAllowed (D S i U A C : ZFSet.{u}) :=
  pairSep (Pick D S i U A C) (insert i S) (taggedPool D i U C)

def taggedLe (M D S i U C R O : ZFSet.{u}) :=
  let T := taggedPool D i U C
  pairSep (fun j k => split M k (Tagged M R O i j)) (insert i S) (prod T T)

theorem tag_old (out : i ∉ S) (hj : j ∈ S) :
    Pick D S i U A C j x ↔ ∃ a ∈ U, x = pair D a ∧ pair j a ∈ A := by
  have ne : j ≠ i := by rintro rfl; exact out hj
  simp only [Pick,hj,ne,true_and,false_and,or_false]

theorem tag_new (out : i ∉ S) :
    Pick D S i U A C i x ↔ ∃ a ∈ C, x = pair i a := by
  simp only [Pick,out,false_and,true_and,false_or]

section
variable {B : Type (u+1)} {ctx : Env M B} {s l m d o h r' v' : B → ZFSet.{u}} (W : Space M)
include W

def pickTest (hd : Slot ctx s) (hs : Slot ctx l) (hi : Slot ctx m) (hu : Slot ctx d)
    (ha : Slot ctx o) (hc : Slot ctx h) (hj : Slot ctx r') (hx : Slot ctx v') :
    Test ctx (fun v => Pick (s v) (l v) (m v) (d v) (o v) (h v) (r' v) (v' v)) :=
  ((Test.mem hj hs).and (Test.someIn W hu ((Test.pairIs W hd.up Slot.new hx.up).and
    (Test.edge W hj.up Slot.new ha.up)))).or
  ((Test.eq hj hi).and (Test.someIn W hc (Test.pairIs W hi.up Slot.new hx.up)))

def taggedTest (hr : Slot ctx s) (ho : Slot ctx l) (hi : Slot ctx m) (hj : Slot ctx d)
    (hx : Slot ctx o) (hy : Slot ctx h) :
    Test ctx (fun v => Tagged M (s v) (l v) (m v) (d v) (o v) (h v)) := by
  have eq := Test.eq hj.up.up.up.up hi.up.up.up.up
  exact cmpTest W hx hy (fun v _ a _ b =>
    (d v = m v → pair a b ∈ l v) ∧ (d v ≠ m v → AtLe (s v) (d v) a b))
    ((eq.imp (Test.edge W Slot.new.up.up Slot.new ho.up.up.up.up)).and
      (eq.not.imp (atTest W hr.up.up.up.up hj.up.up.up.up Slot.new.up.up Slot.new)))

theorem insert_mem (hi : i ∈ M) (hs : S ∈ M) : insert i S ∈ M := by
  have e : ({i} : ZFSet.{u}) ∪ S = insert i S := by
    apply ZFSet.ext
    intro x
    rw [mem_union,mem_singleton,mem_insert_iff]
  exact e ▸ W.union (singleton_mem W hi) hs

theorem tag_mem (hd : D ∈ M) (hi : i ∈ M) (hu : U ∈ M) (hc : C ∈ M) :
    taggedPool D i U C ∈ M :=
  W.union (W.prod (singleton_mem W hd) hu) (W.prod (singleton_mem W hi) hc)

theorem taggedAllowed_mem (hd : D ∈ M) (hs : S ∈ M) (hi : i ∈ M) (hu : U ∈ M)
    (ha : A ∈ M) (hc : C ∈ M) : taggedAllowed D S i U A C ∈ M := by
  have v := ((((two ha hc).cons hu).cons hi).cons hs).cons hd
  exact relation W (insert_mem W hi hs) (tag_mem W hd hi hu hc) v _
    (pickTest W (parameter v 0).up.up (parameter v 1).up.up (parameter v 2).up.up
      (parameter v 3).up.up (parameter v 4).up.up (parameter v 5).up.up Slot.new.up Slot.new)

theorem taggedLe_mem (hd : D ∈ M) (hs : S ∈ M) (hi : i ∈ M) (hu : U ∈ M)
    (hc : C ∈ M) (hr : R ∈ M) (ho : O ∈ M) : taggedLe M D S i U C R O ∈ M := by
  have v := (two hr ho).cons hi
  have h := tag_mem W hd hi hu hc
  exact relation W (insert_mem W hi hs) (W.prod h h) v _
    (splitTest W (ctx := (root M (push i (push R (fun _ => O)))).more.more)
      Slot.new (fun z => Tagged M R O i z.2.1)
      (taggedTest W (parameter v 1).up.up.up.up (parameter v 2).up.up.up.up
        (parameter v 0).up.up.up.up Slot.new.up.up.up Slot.new.up Slot.new))

theorem tagged_iff (hd : D ∈ M) (hi : i ∈ M) (hu : U ∈ M) (hc : C ∈ M)
    (hj : j ∈ insert i S) (hx : x ∈ taggedPool D i U C) (hy : y ∈ taggedPool D i U C) :
    AtLe (taggedLe M D S i U C R O) j x y ↔ Tagged M R O i j x y := by
  have h := tag_mem W hd hi hu hc
  exact rel_pair.trans ((and_iff_right hj).trans ((and_iff_right (pair_mem_prod.mpr ⟨hx,hy⟩)).trans
    (split_iff.trans ((and_iff_right (W.down h hx)).trans (and_iff_right (W.down h hy))))))
end

variable (b0 : Bank M D U A R) (hs : S ∈ M) (sub : S ⊆ D) (hi : i ∈ D)
  (out : i ∉ S) (P : InternalForcing M)

include b0 hs sub hi out in
theorem joined : Bank M (insert i S) (taggedPool D i U P.carrier)
    (taggedAllowed D S i U A P.carrier) (taggedLe M D S i U P.carrier R P.orderCode) := by
  have W := b0.space
  have hm := W.down b0.dom hi
  have m {x y j} := tagged_iff (x := x) (y := y) (j := j) (R := R) (O := P.orderCode) (S := S) W b0.dom hm b0.res P.carrier_mem
  have l {x} (h : x ∈ P.carrier) := W.down P.carrier_mem h
  have k {x} (h : x ∈ U) := W.down b0.res h
  refine ⟨W,insert_mem W hm hs,tag_mem W b0.dom hm b0.res P.carrier_mem,
    taggedAllowed_mem W b0.dom hs hm b0.res b0.allowed P.carrier_mem,
    taggedLe_mem W b0.dom hs hm b0.res P.carrier_mem b0.leBank P.order_mem,?_,?_⟩
  · intro j x hj hx e
    apply (m hj hx hx).mpr
    have a := (rel_pair.mp e).2.2
    rcases mem_insert_iff.mp hj with rfl|h
    · obtain ⟨u,hu,rfl⟩ := (tag_new out).mp a
      exact (cmp_iff hm (l hu) hm (l hu)).mpr ⟨fun _ => P.refl ⟨_,hu⟩,fun n => (n rfl).elim⟩
    · have ne : j ≠ i := by rintro rfl; exact out h
      obtain ⟨u,hu,rfl,z⟩ := (tag_old out h).mp a
      exact (cmp_iff b0.dom (k hu) b0.dom (k hu)).mpr
        ⟨fun e => (ne e).elim,fun _ => b0.refl (sub h) hu z⟩
  · intro j x y z hj hx hy hz a b c e f
    have u := (m hj hx hy).mp e
    have v := (m hj hy hz).mp f
    apply (m hj hx hz).mpr
    rcases mem_insert_iff.mp hj with rfl|h
    · obtain ⟨x,hxa,rfl⟩ := (tag_new out).mp (rel_pair.mp a).2.2
      obtain ⟨y,hya,rfl⟩ := (tag_new out).mp (rel_pair.mp b).2.2
      obtain ⟨z,hza,rfl⟩ := (tag_new out).mp (rel_pair.mp c).2.2
      have u' := (cmp_iff hm (l hxa) hm (l hya)).mp u
      have v' := (cmp_iff hm (l hya) hm (l hza)).mp v
      exact (cmp_iff hm (l hxa) hm (l hza)).mpr
        ⟨fun _ => P.trans (p := ⟨_,hxa⟩) (q := ⟨_,hya⟩) (r := ⟨_,hza⟩) (u'.1 rfl) (v'.1 rfl),
          fun n => (n rfl).elim⟩
    · have ne : j ≠ i := by rintro rfl; exact out h
      obtain ⟨x,hxa,rfl,ax⟩ := (tag_old out h).mp (rel_pair.mp a).2.2
      obtain ⟨y,hya,rfl,ay⟩ := (tag_old out h).mp (rel_pair.mp b).2.2
      obtain ⟨z,hza,rfl,az⟩ := (tag_old out h).mp (rel_pair.mp c).2.2
      have u' := (cmp_iff b0.dom (k hxa) b0.dom (k hya)).mp u
      have v' := (cmp_iff b0.dom (k hya) b0.dom (k hza)).mp v
      exact (cmp_iff b0.dom (k hxa) b0.dom (k hza)).mpr ⟨fun e => (ne e).elim,
        fun _ => b0.trans (sub h) hxa hya hza ax ay az (u'.2 ne) (v'.2 ne)⟩

end MixedBV.Ground.Relative.Native.Signed
end
