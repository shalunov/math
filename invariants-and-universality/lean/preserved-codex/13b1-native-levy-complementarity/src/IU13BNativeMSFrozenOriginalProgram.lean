import IU13BNativeMSOriginalFrozenSource
import IU13BNativeMSOriginalFrozenTypedSource
import IU13BNativeMSReceivingRosterLocality
import IU13BNativeRawNORSupport
import IU13BNativeMSSameRosterLocality

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Skipped IU13B1.Large
variable {M : ZFCModel.{0}}

structure FrozenOriginalProgram (M : ZFCModel.{0}) (π κ : M.obj)
    (P : M.obj → M.obj → Prop) where
  q : M.obj
  program : M.obj
  positiveTree : M.obj
  F : M.obj
  d : M.obj
  tape : M.obj
  H : M.obj
  A : M.obj
  I : M.obj
  z : M.obj
  B : M.obj
  D : M.obj
  L : M.obj
  K : M.obj
  x : M.obj
  typed : ∃ F d, OrdinalGameTree M F d κ positiveTree
  pairing : Pairing M q
  programReal : real M program
  book : Codebook M A I z B D
  root : M.mem x A
  words : words M F
  numbering : M.Map d F M.omega
  distinct : M.InjOn d F
  windows : M.Map H M.omega M.omega
  table : ∀ n u s, M.mem n M.omega → M.sub u n → M.Map s n M.omega →
    (M.atPair tape (M.ordered n u) s ↔
      NORPrefix M M.omega A L K I z B D n u s ∧ SignedPrefix M I z x s false)
  localExact : ∀ (E : ZFCModel.{0}) (e : Inclusion M E),
    WeakRawRosterLocality E (e.j F) (e.j d) (e.j π) (e.j (M.succ M.two)) (e.j q) (e.j tape) (e.j H)
  localOld : WeakRawRosterLocality M F d π (M.succ M.two) q tape H
  numeric : ∀ (E : ZFCModel.{0}) (e : Inclusion M E) a b,
    real E a → E.Map b E.omega E.omega → ∀ sign,
      NumericFrozenTest E (e.j q) (e.j program) sign a b ↔
      FrozenTest E (e.j A) (e.j I) (e.j z) (e.j B) (e.j D) (e.j L) (e.j K) (e.j x) sign a b
  original : ∀ l r, real M l → real M r →
    (P l r ↔ NumericGame M π (M.succ M.two) q program l r) ∧
    (P l r ↔ GameTreeProjects M π κ positiveTree l r)
  stable : ∀ (E : ZFCModel.{0}) (e : Inclusion M E), E.sub E.omegaOne (e.j κ) →
    ∀ l r, NumericGame E (e.j π) (e.j (M.succ M.two)) (e.j q) (e.j program) l r ↔
      GameTreeProjects E (e.j π) (e.j κ) (e.j positiveTree) l r

private def exact_self (M : ZFCModel.{0}) : Inclusion M M :=
  ⟨fun x => x,fun _ _ h => h,fun _ _ => ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,rfl⟩ => h⟩⟩

theorem actual_original_ground_and_receiving_program_source
    {π κ : M.obj} {P : M.obj → M.obj → Prop}
    (grid : Grid M π) (p : Two M P) (cap : M.sub M.omegaOne κ) :
    Nonempty (FrozenOriginalProgram M π κ P) := by
  obtain ⟨q,S,C,A,I,v,B,D,L,K,x,typed,pa,rs,book,root,numeric,orig,stable⟩ :=
    typed_numeric_game_tree_retains_original_source grid p cap
  obtain ⟨F,w,d,dm,di,_⟩ := number_words M
  obtain ⟨_,T,_,_,table⟩ :=
    local_support_table (A := A) (L := L) (K := K) (I := I) (z := v) (B := B) (D := D) (x := x) w false
  obtain ⟨H,hm,loc⟩ := actual_passing_roster_locality (i := M.succ M.two) w dm di grid
  exact ⟨⟨q,S,C,F,d,T,H,A,I,v,B,D,L,K,x,typed,pa,rs,book,root,w,dm,di,hm,table,
    (fun E e => literal_receiving_weak_raw_roster_locality E e (words_check e w) loc),
    literal_same_weak_raw_roster_locality w loc,numeric,
    (fun l r lr rr => ⟨(orig _ _ lr rr).trans (stable M (exact_self M) cap l r).symm,orig _ _ lr rr⟩),
    stable⟩⟩

end IU13B1.NativeProjection
