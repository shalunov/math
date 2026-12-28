import LoomOutputs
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

/-- A membership map on the actual carrier cannot supply the external
transitive model required by the set-based preservation theorem when
the ground omega is nonstandard. Even forward preservation fails. -/
theorem no_external_map (w : Fragment.Bits.Nonstandard V b) (j : V.obj → ZFSet.{0})
    (m : ∀ x y, V.mem x y → j x ∈ j y) : False := by
  have descent : ∀ z : ZFSet.{0}, ∀ x, j x = z → ¬ Fragment.Bits.Nonstandard V x := by
    intro z
    induction z using ZFSet.mem_wf.induction with
    | h z ih =>
      intro x c i
      rcases omega_split i.1 with l|⟨a,t,rfl⟩
      · exact i.2 0 l
      have k : j a ∈ z := c ▸ m _ _ ((V.mem_succ _ _).mpr (.inr rfl))
      exact ih _ k a rfl ⟨t,fun n e => i.2 (n+1) (congrArg V.succ e)⟩
  exact descent _ _ rfl w

theorem no_extension_map (w : Fragment.Bits.Nonstandard V b) (e : Inclusion V E)
    (j : E.obj → ZFSet.{0}) (m : ∀ x y, E.mem x y → j x ∈ j y) : False :=
  no_external_map w (fun x => j (e.j x)) fun _ _ x => m _ _ ((e.mem _ _).mpr x)

end IU13B2.Dyadic.InternalTree.Loom
