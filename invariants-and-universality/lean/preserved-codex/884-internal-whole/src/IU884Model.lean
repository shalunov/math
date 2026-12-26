import IU884InternalPieces
import IU823Sem

open IU16410
namespace InvariantsUniversality.Internal884.Bind
open ZF
universe u
variable {M : Type u} [lang.Structure M]

omit [lang.Structure M] in
theorem weaken {ι : Type} {f : (ι → M) → M} (h : Arg f) :
    Arg (fun e : ι ⊕ Unit → M => f (FO.liftEnv e)) := by
  cases h with
  | const a => exact Arg.const a
  | read i => exact Arg.read (Sum.inl i)

theorem interpret (p : Formula) {ι : Type} (s : (ι → M) → Nat → M)
    (h : ∀ i, Arg (fun e => s e i)) : FO (fun e => p.holds belongs (s e)) := by
  induction p generalizing ι with
  | eq i j => exact FO.eq (h i) (h j)
  | mem i j => exact FO.mem (h i) (h j)
  | bot =>
    exact ⟨⊥,fun _ => FirstOrder.Language.Formula.realize_bot⟩
  | imp p q a b => exact FO.imp (a s h) (b s h)
  | all p a =>
    apply FO.all (b := fun e x => p.holds belongs (push x (s e)))
    apply a (fun e => push (FO.last e) (s (FO.liftEnv e)))
    rintro (_|i)
    · exact Arg.read (Sum.inr ())
    · exact weaken (h i)

variable [ZF M]
abbrev model (M : Type u) [lang.Structure M] [ZF M] : IU823FO.Model where
  obj := M
  mem := belongs
  empty := ∅ₘ
  pair := pair
  sUnion := join
  power := power
  omega := ωₘ
  app := fun _ _ => ∅ₘ
  omegaOne := ∅ₘ
  omegaTwo := ∅ₘ
  K := ∅ₘ
  ext := fun _ _ => ZF.ext
  empty_spec := zero
  pair_spec := fun _ _ _ => ZF.pair_spec
  union_spec := fun _ _ => join_spec
  power_spec := fun _ _ => ZF.power_spec
  infinity := by
    refine ⟨⟨zero_nat,fun _ => next_nat⟩,fun a ha => infinity.2.2 a ha.1 ?_⟩
    intro x y h e
    have eq : y = succ x := ZF.ext fun z => (e z).trans (mem_succ x z).symm
    exact eq.symm ▸ (ha.2 x h : succ x ∈ₘ a)
  foundation := ZF.foundation
  separation := fun p s a => ZF.separation a (fun x => p.holds belongs (push x s))
    (interpret p (fun e : Unit → M => push (e ()) s) (by
      rintro (_|i)
      · exact Arg.read ()
      · exact Arg.const (s i)))
  replacement := fun p s a => ZF.replacement a
    (fun x y => p.holds belongs (push y (push x s)))
    (interpret p (fun e : Bool → M => push (e true) (push (e false) s)) (by
      rintro (_|_|i)
      · exact Arg.read true
      · exact Arg.read false
      · exact Arg.const (s i)))

abbrev Bitstream (M : Type u) [lang.Structure M] [ZF M] := IU823FO.Real (model M)
abbrev Index (M : Type u) [lang.Structure M] [ZF M] := IU823FO.N (model M)

end InvariantsUniversality.Internal884.Bind
