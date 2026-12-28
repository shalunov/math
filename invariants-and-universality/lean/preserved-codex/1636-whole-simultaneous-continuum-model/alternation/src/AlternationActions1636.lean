import AlternationPull1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Alternation
open Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

variable {s : Letters G} {G' : GroupCode V} {r t : Seq G} {u' v' : Point G'}
  {D' : V.obj → Point G'}

theorem Realizes.inverse (p : Realizes s X D' r u') (g : Part s K X μ)
    (a : Reading s X D') (l : V.mem k K) (d : ∀ x y : Point G, μ k x.v y.v = (x⁻¹).v)
    (op : ∀ {r t u v}, Realizes s X D' r u → Realizes s X D' t v → Realizes s X D' (r*t) (u*v)) :
    Realizes s X D' r⁻¹ u'⁻¹ := by
  obtain ⟨x,h,rfl,m⟩ := p.witness
  have b : Realizes s X D' r⁻¹ (D' (rows V μ k x x)) := by
    refine ⟨_,g.closed _ l h h,rfl,?_⟩
    intro i hi
    rw [g.sig.row_at l (g.legal h) (g.legal h) (w:=fun x _ => x⁻¹) d hi]
    unfold zip
    rw [m i hi]
    rfl
  have w := op p b
  have e := (a.zero w).mpr (by rw [mul_inv_cancel];exact Null.unit s)
  rw [inv_eq_of_mul_eq_one_right e]
  exact b

open scoped commutatorElement

theorem group_read (k : MultiplicativeLaw s)
    (g : Guest s V.two E A X Y f I (Conjugation.operation G))
    (m : Represents V Y M (law V f I (Conjugation.operation G) V.empty))
    (b : Language.Hom V.toSets Y M G'.carrier G'.mul) :
    ∃ D' : V.obj → Point G', HasOps s X D' (fun x y => ⁅x,y⁆) := by
  obtain ⟨J,l,j,h⟩ := b
  have a : Includes g G' J := ⟨l,j⟩
  have e := a.hom (two_tags V).1 m h
  have d (x y : Point G) : Conjugation.operation G V.empty x.v y.v = (x*y).v :=
    Conjugation.productAt G x.mem y.mem
  have z := a.read e (two_tags V).1 d
  have op {r t u v} (p : Realizes s X (pull G' f J) r u) (q : Realizes s X (pull G' f J) t v) :
      Realizes s X (pull G' f J) (r*t) (u*v) :=
    p.act q g.part (two_tags V).1 (w:=(· * ·)) d (op:=(· * ·)) e
  have inv {r u} (p : Realizes s X (pull G' f J) r u) :=
    p.inverse g.part z (two_tags V).2.1 (fun x _ => Conjugation.inverseAt G x.mem _) op
  refine ⟨_,z,op,?_⟩
  intro r t u v p q
  rw [k.formula]
  exact op (op (op p q) (inv p)) (inv q)

open Derivation (Scaled Ring)

theorem lie_read {R' : Ring V} {s' : Letters R'.G} {S' : Ring V} {P : V.obj}
    (k : s'.br = R'.br) (a : Scaled R' K A B e L E μ)
    (g : Guest s' L E S X Y f I μ) (p : Represents V Y P (law V f I μ V.one))
    (m : Represents V Y M (law V f I μ V.empty))
    (b : Derivation.Embedding V.toSets Y P M S'.space S'.G.mul S'.M) :
    ∃ D' : V.obj → Point S'.G, HasOps s' X D' S'.br := by
  obtain ⟨J,l,j,h⟩ := b
  have t : Includes g S'.G J := ⟨l,j⟩
  have add : V.mem V.one L := (a.alphabet _).mpr (.inr (.inl rfl))
  have e := t.hom add p (fun _ _ u v => (h _ _ u v).1)
  have d (x y : Point R'.G) : μ V.one x.v y.v = (x*y).v := (a.agr _ _ x.mem y.mem).2.1
  refine ⟨_,t.read e add d,?_,?_⟩
  · intro _ _ _ _ u v
    exact u.act v g.part add (w:=(· * ·)) d (op:=(· * ·)) e
  intro r w u v x y
  have mul := symbol_mul a.alphabet
  refine x.act y g.part mul (w:=s'.br) (fun i j => by rw [k];exact (a.agr _ _ i.mem j.mem).1) ?_
  intro i j b c
  apply Point.ext
  change _ = V.productAt S'.M _ _
  rw [t.step b c mul m,t.value b,t.value c]
  exact (h _ _ (ev_mem g.image.map b) (ev_mem g.image.map c)).2

end Alternation
end Interval
end IU1636.Relative
