import IU11121RowsJoinField
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def RawBounded (V : ZFCModel.{0}) (C e μ g : V.obj) :=
  V.Map g e C ∧ (∀ a x y, V.atPair g a x → V.atPair μ a y → V.sub x y) ∧
    ∀ a u t x y z, V.atPair g a x → V.atPair g u y → V.atPair g t z →
      Disjoint V.toSets a u → UnionOf V.toSets a u t → Add V.toSets x y z

theorem dRawBounded (V : ZFCModel.{0}) (C e μ g : Nat) :
    V.D (fun s => RawBounded V (s C) (s e) (s μ) (s g)) := by
  unfold RawBounded Disjoint UnionOf
  apply D.both (D.graph V g e C)
  repeat' first | apply dAdd | apply D.neg | apply D.both | apply D.every | apply D.imp | apply D.iff | apply D.either |
    apply D.atPair | apply D.atom

theorem bounded_iff (se : FieldE V i e) (ed : V.sub e d) (pr : ChargeE V d μ) :
    RawBounded V (money V) e μ g ↔ ChargeE V e g ∧ BelowE V e g μ := by
  constructor
  · rintro ⟨mg,le,add⟩
    refine ⟨⟨mg,fun a u t ma mu dis un => (amount_read _ _ _).mp ?_⟩,?_⟩
    · exact add _ _ _ _ _ _ (qty_at mg ma) (qty_at mg mu)
        (qty_at mg (se.2.2.2 _ _ _ ma mu un)) dis un
    exact fun _ ma => le _ _ _ (qty_at mg ma) (qty_at pr.1 (ed _ ma))
  rintro ⟨cg,l⟩
  refine ⟨cg.1,?_,?_⟩
  · intro a x y ax ay
    have m := (pair_domain cg.1 ax).1
    rw [← map_at cg.1 ax,← map_at pr.1 ay,← qty_val cg.1 m,← qty_val pr.1 (ed _ m)]
    exact l _ m
  intro a u t x y z ax uy tz dis un
  have ma := (pair_domain cg.1 ax).1
  have mu := (pair_domain cg.1 uy).1
  have mt := (pair_domain cg.1 tz).1
  rw [← map_at cg.1 ax,← map_at cg.1 uy,← map_at cg.1 tz,
    ← qty_val cg.1 ma,← qty_val cg.1 mu,← qty_val cg.1 mt]
  exact (amount_read _ _ _).mpr (cg.2 _ _ _ ma mu dis un)

def More (V : ZFCModel.{0}) (i b d μ h g : V.obj) :=
  ∃ e, FieldE V i e ∧ V.sub b e ∧ V.sub e d ∧ V.sub h g ∧ ChargeE V e g ∧ BelowE V e g μ

def ClosedPairs (V : ZFCModel.{0}) (e : V.obj) :=
  (∀ a u t, V.mem a e → V.mem u e → Diff V.toSets a u t → V.mem t e) ∧
  ∀ a u t, V.mem a e → V.mem u e → UnionOf V.toSets a u t → V.mem t e

theorem more_set (al : FieldE V i b) (sd : FieldE V i d) (pr : ChargeE V d μ) (h : V.obj) :
    ∃ G, ∀ g, V.mem g G ↔ More V i b d μ h g := by
  obtain ⟨p,cp⟩ := V.cartesian d (money V)
  obtain ⟨G,ev⟩ := V.cut (V.power p) (push b (push d (push h (push (money V) (V.env μ)))))
    (fun s => ∃ e, V.sub (s 1) e ∧ V.sub e (s 2) ∧ V.sub (s 3) (s 0) ∧
      ClosedPairs V e ∧ RawBounded V (s 4) e (s 5) (s 0)) (by
        apply D.some
        apply D.both (D.sub V 2 0)
        apply D.both (D.sub V 0 3)
        apply D.both (D.sub V 4 1)
        apply D.both
        · unfold ClosedPairs Diff UnionOf
          int16410
        exact dRawBounded V 5 0 6 1)
  refine ⟨G,fun g => (ev _).trans ?_⟩
  constructor
  · rintro ⟨_,e,be,ed,hg,cl,m⟩
    have se : FieldE V i e := ⟨fun _ a => sd.1 _ (ed _ a),be _ al.2.1,cl⟩
    exact ⟨e,se,be,ed,hg,(bounded_iff se ed pr).mp m⟩
  rintro ⟨e,se,be,ed,hg,cg,l⟩
  refine ⟨(V.laws.power_spec _ _).mpr ?_,e,be,ed,hg,se.2.2,(bounded_iff se ed pr).mpr ⟨cg,l⟩⟩
  intro z mz
  obtain ⟨a,ma,rfl⟩ := cg.1.1 _ mz
  exact (cp _).mpr ⟨_,_,ed _ ma,(cg.1.2 _ ma).1,rfl⟩

end
end IU11121.Spectra.FreshRows
