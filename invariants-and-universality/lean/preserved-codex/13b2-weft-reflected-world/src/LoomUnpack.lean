import LoomLocalBook
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open Fragment
/-- Replacement along a fixed formula on rows. This is a closure
instance on arbitrary parameters, including ones that are not codes. -/
def ReplaceRows (V : ZFCModel.{0}) (U : V.obj) :=
  ∀ A X T π f, V.mem A U → V.mem X U → V.mem T U → V.mem π U → V.mem f U →
    ∃ g, V.mem g U ∧ V.Map g A (V.power T) ∧
      ∀ x, V.mem x A → Output V V.omega V.empty X T π f x (V.app g x)

theorem regular_rows (h : Universe V k d H) : ReplaceRows V H := by
  intro A X T π f a _ t _ _
  obtain ⟨R,m⟩ := V.relate A (V.power T)
    (push V.omega (push V.empty (push X (push T (push π (V.env f))))))
    (fun s => Output V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1))
    (by unfold Output
        repeat first | apply StemCode.dRead | apply ZFCModel.D.orderedEq | apply ZFCModel.D.atom | apply ZFCModel.D.both |
                       apply ZFCModel.D.iff | apply ZFCModel.D.every | apply ZFCModel.D.some)
  change V.Rel A (V.power T) R (Output V V.omega V.empty X T π f) at m
  obtain ⟨g,l⟩ := m.map (by
    intro x _
    obtain ⟨_,u⟩ := V.cut T
      (push V.omega (push V.empty (push X (push π (push f (V.env x))))))
      (fun s => ∃ i q, s 0 = V.ordered i q ∧ StemCode.Read V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) i q)
      (by repeat first | apply StemCode.dRead | apply ZFCModel.D.orderedEq | apply ZFCModel.D.both | apply ZFCModel.D.some)
    exact ⟨_,(V.laws.power_spec _ _).mpr (fun _ i => ((u _).mp i).1),u,
      fun _ _ y => V.laws.ext _ _ (fun i => (y i).trans (u i).symm)⟩)
  exact ⟨_,small_map h a g (fun _ i => h.subset t ((V.laws.power_spec _ _).mp (g.2 _ i).1)),g,l⟩

def Restricted (V : ZFCModel.{0}) (Q X d g : V.obj) :=
  (∃ T, V.Product V.omega Q T ∧ V.Map g X (V.power T)) ∧
    ∀ x, V.mem x X → V.app g x = V.app d x

theorem local_decoder (o : ReplaceRows V U) (r : FirstTrace.Roster V U X P)
    (q : V.mem Q U) (p : V.mem π U) (j : V.mem f U) (m : V.Map f Q X)
    (a : Decoder V Q π f d) :
    ∃ g, V.mem g U ∧ Restricted V Q X d g := by
  obtain ⟨T,t,b⟩ := r.model.product r.model.omega q
  obtain ⟨g,u,l,k⟩ := o _ _ _ _ _ r.space r.space t p j
  refine ⟨_,u,⟨T,b,l⟩,?_⟩
  intro x i
  have h := a.2 _ ((r.points _).mp i).2
  have abs (n y) : StemCode.Read V V.omega V.empty X π f x n y ↔
      StemCode.Read V V.omega V.empty (C V) π f x n y := by
    unfold StemCode.Read
    exact and_congr_right fun _ =>
      ⟨fun ⟨_,z,w,t⟩ => ⟨_,((r.points _).mp z).2,w,t⟩,
        fun ⟨_,_,w,t⟩ => ⟨_,(pair_domain m w).2,w,t⟩⟩
  apply V.laws.ext
  intro z
  rw [k _ i]
  constructor
  · rintro ⟨v,n,y,rfl,e⟩
    obtain ⟨c,d⟩ := (product_entry b _ _).mp v
    exact (h.2 _ _ c d).mpr ((abs _ _).mp e)
  intro c
  obtain ⟨_,_,n,w,rfl⟩ := h.1 _ c
  exact ⟨(product_entry b _ _).mpr ⟨n,w⟩,_,_,rfl,(abs _ _).mpr ((h.2 _ _ n w).mp c)⟩

end IU13B2.Dyadic.InternalTree.Loom
