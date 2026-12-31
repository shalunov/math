import MartinLR.Recovery.Limit
import MartinLR.Recovery.Score
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

open RR.Internal.Chart
variable {R T : Real M → Real M → Prop} {o : AddressOrder M}

/-- Product order by blocks. The order on the right can be an arbitrary
internal ordinal of hidden rows in its bit-address presentation. -/
def Blocks (R T : Real M → Real M → Prop) (a b : Real M) :=
  R (evenPart a) (evenPart b) ∧
    (evenPart a = evenPart b → T (oddPart a) (oddPart b))

theorem blocks_iff :
    Blocks R T (join m t) (join r s) ↔ R m r ∧ (m = r → T t s) := by
  simp only [Blocks,even_join,odd_join]

theorem blocksD (d : BiRegion M R) (e : BiRegion M T) : BiRegion M (Blocks R T) := by
  intro Γ A x y a b
  have l := evenD a
  have r := evenD b
  exact (d l r).and (((l.v.eq r.v).congr (fun _ => ⟨Real.ext,fun v => v ▸ rfl⟩)).imp
    (e (oddD a) (oddD b)))

theorem blocks_anti (p : ∀ a b, R a b → R b a → a = b)
    (q : ∀ a b, T a b → T b a → a = b) (a b) (u : Blocks R T a b) (v : Blocks R T b a) :
    a = b := by
  have e := p _ _ u.1 v.1
  have w := q _ _ (u.2 e) (v.2 e.symm)
  calc
    a = join (evenPart a) (oddPart a) := (join_parts _).symm
    _ = join (evenPart b) (oddPart b) := by rw [e,w]
    _ = b := join_parts _

theorem lexD : BiRegion M LexLE := by
  intro Γ A x y a b
  apply D.allN
  let i := Num.norm (V.last A)
  exact (agreeD a.up b.up i).imp
    (((bitD a.up i).eq (Num.const _)).imp ((bitD b.up i).eq (Num.const _)))

theorem lex_anti (a b : Real M) (p : LexLE a b) (q : LexLE b a) : a = b :=
  Minimum.unique (K:=fun x => x = a ∨ x = b)
    ⟨.inl rfl,fun _ e => e.elim (fun t => t.symm ▸ (show LexLE a a from fun _ _ => id))
      (fun t => t.symm ▸ p)⟩
    ⟨.inr rfl,fun _ e => e.elim (fun t => t.symm ▸ q)
      (fun t => t.symm ▸ (show LexLE b b from fun _ _ => id))⟩

theorem first_mark (h : MarkAt (Blocks R T) x (join m t)) : MarkAt R x m := by
  obtain ⟨r,P,d,v,l⟩ := h
  exact ⟨(vanLambalgen.mp r).1,_,project_join d,⟨t,v⟩,
    fun _ ⟨_,a⟩ => (blocks_iff.mp (l _ a)).1⟩

theorem remaining_mark (h : MarkAt (Blocks R T) x (join m t)) :
    MarkAt T (join x m) t := by
  obtain ⟨r,P,d,v,l⟩ := h
  have p := ((Reader.fixed (join_r x m)).weave (Reader.self _)).pull (ec_mono d (join_l _ _))
  exact ⟨(vanLambalgen.mp r).2,_,p,v,fun _ a => (blocks_iff.mp (l _ a)).2 rfl⟩

theorem first_minimum (h : MarkAt (Blocks LexLE T) x (join m t)) :
    FirstJump.Minima.Internal.RandomMinimum x m := first_mark h

theorem outside_ne (x : Real M) : ∃ t, Outside x t := by
  have p : (1 : N M) < pow 1 := by
    rw [pow,show (1 : N M) = S 0 from rfl,stretch_s,stretch_zero,ps,p0]
    exact next _
  exact survivor (U:=Joint.test x) p (Joint.paid (Joint.mark x) 0)

theorem outside_closed (x : Real M) : EffectivelyClosed x (Outside x) :=
  ⟨_,(FirstJump.Minima.Internal.universal x).1,fun _ => Iff.rfl⟩

theorem mark_exists (o : AddressOrder M) (x : Real M) : ∃ m, MarkAt o.Lex x m := by
  obtain ⟨m,h⟩ := o.compact_minimum (outside_closed x) (outside_ne x)
  exact ⟨m,h.1.random,_,outside_closed x,h⟩

theorem extend_mark (o : AddressOrder M) (h : MarkAt R x m) :
    ∃ t, MarkAt (Blocks R o.Lex) x (join m t) := by
  obtain ⟨r,P,d,u,l⟩ := h
  obtain ⟨t,v,g⟩ := o.compact_minimum (outside_closed (join x m)) (outside_ne _)
  let z := Reader.self x
  have a := ec_inter (z.even.pull d)
    (((Reader.fixed (TLe.refl x)).weave z.even).avoid z.odd)
  refine ⟨t,vanLambalgen.mpr ⟨r,v.random⟩,_,a,?_,?_⟩
  · simpa only [id,even_join,odd_join] using (show P m ∧ Outside (join x m) t from ⟨u,v⟩)
  intro b e
  obtain ⟨y,s,rfl⟩ := join_surj b
  simp only [id,even_join,odd_join] at e
  refine blocks_iff.mpr ⟨l _ e.1,fun f => g _ ?_⟩
  rw [f]
  exact e.2

theorem extend_minimum (o : AddressOrder M)
    (h : FirstJump.Minima.Internal.RandomMinimum x m) :
    ∃ t, MarkAt (Blocks LexLE o.Lex) x (join m t) :=
  extend_mark (R:=LexLE) o h

theorem blocks_minimum (o : AddressOrder M) (d : EffectivelyClosed x P)
    (e : ∃ z, P z) : ∃ m, Least (Blocks LexLE o.Lex) P m := by
  obtain ⟨z,h⟩ := e
  obtain ⟨a,b,rfl⟩ := join_surj z
  obtain ⟨U,_,v⟩ := project_join d
  obtain ⟨m,w,g⟩ := least_closed ⟨a,(v a).mp ⟨b,h⟩⟩
  obtain ⟨t,u,j⟩ := o.compact_minimum
    (((Reader.fixed (join_r x m)).weave (Reader.self _)).pull (ec_mono d (join_l _ _)))
    ((v m).mpr w)
  refine ⟨join m t,u,?_⟩
  intro y q
  obtain ⟨r,s,rfl⟩ := join_surj y
  exact blocks_iff.mpr ⟨g r ((v _).mp ⟨s,q⟩),fun f => j s (by change P (join m s);rwa [f])⟩

end MartinLR.Recovery
