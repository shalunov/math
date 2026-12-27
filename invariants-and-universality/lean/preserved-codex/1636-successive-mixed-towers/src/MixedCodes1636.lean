import Hosts1645
import RelativeDensity1636

/-! The raw operation fields on mixed names need not have a small
function space. Equality of their tables on checked arguments suffices
for an embedding on all names, including on every smaller Boolean piece. -/
noncomputable section
namespace IU.Model1636.Mixed
open Cardinal IU1631 IU1632 IU1645 EastonGround DeltaCount
variable {B I : Type} [CompleteBooleanAlgebra B]
abbrev V := Color lam
abbrev Pt (B : Type) [CompleteBooleanAlgebra B] := Val B lam
abbrev GCode (B : Type) [CompleteBooleanAlgebra B] :=
  (V → B) × Pt B × (V → V → Pt B)

def atom (i : V) : Pt B := TG.point (Equiv.refl V) i

def recordG (G : GroupName B lam) : GCode B :=
  (fun i => G.carrier (atom i),G.unit,fun i j => G.mul (atom i) (atom j))

theorem records_mem {G H : GroupName B lam} (hg : G.Laws ⊤) (hh : H.Laws ⊤)
    (h : recordG G = recordG H) {q : B} {x : Pt B} (hx : G.has q x) : H.has q x := by
  refine TG.casesName (Equiv.refl V) q x fun p hp i hi => hh.ext p le_top (atom i) x ?_
    (hi.trans_eq (Index.agree_symm _ _))
  have he : G.carrier (atom i) = H.carrier (atom i) := congrFun (congrArg Prod.fst h) i
  exact (hg.ext p le_top x _ (hp.trans hx) hi).trans_eq he

theorem records_embed {G H : GroupName B lam} (hg : G.Laws ⊤) (hh : H.Laws ⊤)
    (h : recordG G = recordG H) : G.embedsBy H ⊤ id := by
  refine ⟨fun _ _ _ => records_mem hg hh h,fun _ _ _ _ _ _ => Iff.rfl,?_,?_⟩
  · intro q _ x y hx hy
    refine TG.casesName (Equiv.refl V) q x fun p hp i hi =>
      TG.casesName (Equiv.refl V) p y fun r hr j hj => ?_
    have he : G.mul (atom i) (atom j) = H.mul (atom i) (atom j) :=
      congrFun (congrFun (congrArg (fun z => z.2.2) h) i) j
    have hq := hr.trans hp
    have h₁ := hg.mul_congr r le_top x y (atom i) (atom j) (hq.trans hx) (hq.trans hy)
      (hr.trans hi) hj
    have h₂ := hh.mul_congr r le_top x y (atom i) (atom j)
      (hq.trans (records_mem hg hh h hx)) (hq.trans (records_mem hg hh h hy)) (hr.trans hi) hj
    rw [he] at h₁
    exact Test.trans h₁ (h₂.trans_eq (Index.agree_symm _ _))
  · have he : G.unit = H.unit := congrArg (fun z => z.2.1) h
    simpa only [id_eq,he] using (Index.agree_self H.unit).ge

abbrev TCode (B I : Type) [CompleteBooleanAlgebra B] :=
  (I → GCode B) × GCode B × ((I → V) → Pt B)

def recordT (T : TensorName B I lam) : TCode B I :=
  (fun i => recordG (T.input i),recordG T.output,fun x => T.op (fun i => atom (x i)))

theorem same_tensor [Finite I] {T H : TensorName B I lam} (ht : T.Laws ⊤) (hh : H.Laws ⊤)
    (h : recordT T = recordT H) : T.embeds H ⊤ := by
  have hi (i : I) : recordG (T.input i) = recordG (H.input i) :=
    congrFun (congrArg Prod.fst h) i
  have ho : recordG T.output = recordG H.output := congrArg (fun z => z.2.1) h
  refine ⟨fun _ => id,id,fun i => records_embed (ht.inputs i).1 (hh.inputs i).1 (hi i),
    records_embed ht.out.1 hh.out.1 ho,?_⟩
  intro q _ x hx
  let : Nonempty V := colorNonempty uncountable_lam.le
  refine TG.casesTuple (Equiv.refl V) q x fun p hp u hu => ?_
  let y (i : I) : Pt B := atom (u i)
  have hy : T.typed p y := fun i =>
    (ht.inputs i).1.ext p le_top _ _ (hp.trans (hx i)) (hu i)
  have tr {a : I → Pt B} (ha : T.typed p a) : H.typed p a :=
    fun i => records_mem (ht.inputs i).1 (hh.inputs i).1 (hi i) (ha i)
  have hx' : T.typed p x := fun i => hp.trans (hx i)
  have he : T.op y = H.op y := congrFun (congrArg (fun z => z.2.2) h) u
  have h₁ := ht.congr p le_top x y hx' hy hu
  have h₂ := hh.congr p le_top x y (tr hx') (tr hy) hu
  rw [he] at h₁
  exact Test.trans h₁ (h₂.trans_eq (Index.agree_symm _ _))

theorem point_bound (h : IU1635.Hyp lam theta nu) (hs : #B ≤ theta) : #(Pt B) ≤ theta := by
  have hinj : Function.Injective (fun z : Pt B => z.piece) := by
    rintro ⟨f,_,_⟩ ⟨g,_,_⟩ he
    change f = g at he
    subst g
    rfl
  exact (mk_le_of_injective hinj).trans (IU1635.arrow_bound h label_card.le hs)

theorem group_bound (h : IU1635.Hyp lam theta nu) (hs : #B ≤ theta) : #(GCode B) ≤ theta :=
  let t := point_bound h hs
  IU1635.prod_bound h.big (IU1635.arrow_bound h label_card.le hs)
    (IU1635.prod_bound h.big t (IU1635.arrow_bound h label_card.le
      (IU1635.arrow_bound h label_card.le t)))

theorem tensor_bound [Finite I] (h : IU1635.Hyp lam theta nu) (hs : #B ≤ theta) :
    #(TCode B I) ≤ theta := by
  have hi : #I < ℵ₀ := lt_aleph0_iff_finite.mpr inferInstance
  have hm : #(I → V) ≤ lam := by
    rw [mk_arrow,lift_id,lift_id,show #V = lam from label_card]
    exact Cardinal.pow_le h.omega hi
  have hg := group_bound h hs
  exact IU1635.prod_bound h.big (IU1635.arrow_bound h (hi.le.trans h.omega) hg)
    (IU1635.prod_bound h.big hg (IU1635.arrow_bound h hm (point_bound h hs)))
end IU.Model1636.Mixed
