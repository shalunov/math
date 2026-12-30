import FirstJump.Transfer.Compatibility

open IU16410 IU823FO IU821FO IU8111 IU8114 FirstJump
open FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}} {x y m : Real M} {F : Real M → M.obj}

-- These are the literal scalar predicates from InternalSpec and Minima.
theorem names_client :
    FirstJump.Internal.LeftCE x m ↔ Minima.Internal.RationalLeftCE x m :=
  leftCE_iff_rational

theorem point_client :
    FirstJump.Internal.Tested F x ↔
      ∃ y : Real M, F x = degree y ∧ Minima.Internal.CommonTest x y :=
  tested_iff

-- Expand the output into the two actual model functions, with no new assumptions.
theorem programs_client (d : FirstJump.Internal.Above F x) (h : FirstJump.Internal.Tested F x)
    (e : F x = degree y) (r : Minima.Internal.RandomMinimum x m) :
    ∃ (a b : Fn M) (V W : Real M), Computes (bit y) a ∧ Enumerates a V ∧
      Computes (bit (jump x)) b ∧ Enumerates b W ∧ Budget W ∧
      ∀ j, OpenAt V j m ∧ ∀ t, OpenAt V j t → OpenAt W j t :=
  transfer_tested d h e r

#print axioms names_client
#print axioms point_client
#print axioms programs_client
#check FirstJump.Transfer.Internal.leftCE_iff_rational
#print axioms FirstJump.Transfer.Internal.leftCE_iff_rational
#check FirstJump.Transfer.Internal.dyadic_to_rational
#print axioms FirstJump.Transfer.Internal.dyadic_to_rational
#check FirstJump.Transfer.Internal.rational_to_dyadic
#print axioms FirstJump.Transfer.Internal.rational_to_dyadic
#check FirstJump.Transfer.Internal.strictGap
#print axioms FirstJump.Transfer.Internal.strictGap
#check FirstJump.Transfer.Internal.upperCut
#print axioms FirstJump.Transfer.Internal.upperCut
#check FirstJump.Transfer.Internal.lowerCut
#print axioms FirstJump.Transfer.Internal.lowerCut
#check FirstJump.Transfer.Internal.rounded_reaches
#print axioms FirstJump.Transfer.Internal.rounded_reaches
#check FirstJump.Transfer.Internal.rounded_tolerance
#print axioms FirstJump.Transfer.Internal.rounded_tolerance
#check FirstJump.Transfer.Internal.change_oracle
#print axioms FirstJump.Transfer.Internal.change_oracle
#check FirstJump.Transfer.Internal.transfer_programs
#print axioms FirstJump.Transfer.Internal.transfer_programs
#check FirstJump.Transfer.Internal.at_programs
#print axioms FirstJump.Transfer.Internal.at_programs
#check FirstJump.Transfer.Internal.commonTest_iff_dyadic
#print axioms FirstJump.Transfer.Internal.commonTest_iff_dyadic
#check FirstJump.Transfer.Internal.tested_iff
#print axioms FirstJump.Transfer.Internal.tested_iff
#check FirstJump.Transfer.Internal.cofinal_tested_iff
#print axioms FirstJump.Transfer.Internal.cofinal_tested_iff
#check FirstJump.Transfer.Internal.transfer_dyadic
#print axioms FirstJump.Transfer.Internal.transfer_dyadic
#check FirstJump.Transfer.Internal.transfer_tested
#print axioms FirstJump.Transfer.Internal.transfer_tested
#check FirstJump.Transfer.Internal.tested_iff_programs
#print axioms FirstJump.Transfer.Internal.tested_iff_programs
#check FirstJump.Transfer.Internal.cofinal_programs
#print axioms FirstJump.Transfer.Internal.cofinal_programs
#check FirstJump.Transfer.Internal.terminal_name
#print axioms FirstJump.Transfer.Internal.terminal_name
#check FirstJump.Transfer.Internal.rational_name_all
#print axioms FirstJump.Transfer.Internal.rational_name_all
#check FirstJump.Transfer.Internal.name_minima
#print axioms FirstJump.Transfer.Internal.name_minima
#check FirstJump.Transfer.Internal.minima_iff_rational
#print axioms FirstJump.Transfer.Internal.minima_iff_rational
#check FirstJump.Transfer.Internal.dyadic_iff_name
#print axioms FirstJump.Transfer.Internal.dyadic_iff_name
